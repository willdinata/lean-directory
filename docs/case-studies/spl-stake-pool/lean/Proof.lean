-- Candidate 2 (UNPROVEN, text-only draft for b-029; NOT compiled, NOT submitted).
-- Repair of candidate 1, which failed CI run 50280277566. Changes per error:
-- (1) Proof.lean:26:50 (`simpa using hT` U64 = 0#u64 mismatch): conversions now
--     go through `Aeneas.Std.UScalar.eq_equiv` / `neq_to_neq_val` (verified in
--     .lake/packages/aeneas/backends/lean/Aeneas/Std/Scalar/Core.lean:912/999),
--     with `first | exact | simpa` as fallback.
-- (2) Proof.lean:42:18 (`mul_le_mul_left'` unknown): replaced by
--     `Nat.mul_le_mul_left` (verified in core Lean Init/Data/Nat/Basic.lean:747,
--     signature `Nat.mul_le_mul_left (k) (h : n ≤ m) : k * n ≤ k * m`).
-- (3) Proof.lean:35/:69 (mul_comm goal): `Nat.div_le_of_le_mul` needs
--     `m ≤ k * n` for `m / k ≤ n` (verified Init/Data/Nat/Div/Basic.lean:434),
--     so the calc steps now end at `supply' * lamports` via a final
--     `Nat.mul_comm` step.
-- (4) Proof.lean:61:60 (congrArg mismatch; checked_*_bv_spec simp args UNUSED):
--     extraction rewritten. Instead of full `simp` + `split_ifs` (which left
--     the do-blocks unreduced because `lift` is not @[simp] and `bind_ok`
--     cannot fire on a non-`ok` argument), use the repo's own
--     prove_checked-style unfolding set (`lift`, `bind_ok`, `branch`,
--     `from_residual`, `Result.ok`, `try_from`, `tryFromUScalar`), then
--     `cases` on the checked_mul / checked_div Option results and read the
--     Nat equations off the `*_bv_spec` match statements
--     (Mul.lean:33/42, Div.lean:33/50), and `split` on the remaining `if`s.
--     `Result.ok` equations are discharged with the verified
--     `Aeneas.Std.Result.ok_injective` (Primitives.lean:148) + `Option.some.inj`.
-- Least-sure: whether `simp only` reduces the matches after each `cases`,
--     whether `split` finds the try_from `if` inside the final `bind`,
--     and the `(0#u64).val = 0` step by `rfl`.
import SplStakePoolCore

theorem spl_stake_pool_core.state.StakePool.deposit_then_withdraw_no_profit
    (pool pool' : spl_stake_pool_core.state.StakePool) (lamports tokens out : Aeneas.Std.U64)
    (hempty : pool.pool_token_supply.val = 0 → pool.total_lamports.val = 0)
    (hdeposit : spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit pool lamports =
      Aeneas.Std.Result.ok (some tokens))
    (hlamports : pool'.total_lamports.val = pool.total_lamports.val + lamports.val)
    (hsupply : pool'.pool_token_supply.val = pool.pool_token_supply.val + tokens.val)
    (hwithdraw : spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount pool' tokens =
      Aeneas.Std.Result.ok (some out)) :
    out.val ≤ lamports.val := by
  -- (1) Withdrawal, in Nat terms: either out = 0 (below-one-lamport branch
  --     or zero-denominator branch), or out is the floor quotient.
  have hwd : out.val = 0 ∨
      out.val = tokens.val * pool'.total_lamports.val / pool'.pool_token_supply.val := by
    simp only [spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount,
      Aeneas.Std.lift, Aeneas.Std.bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.result.Result.ok,
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
      Aeneas.Std.core.num.tryFromUScalar] at hwithdraw
    cases hmul : Aeneas.Std.U128.checked_mul
        (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 tokens)
        (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool'.total_lamports) with
    | none =>
      simp only [hmul, Aeneas.Std.bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at hwithdraw
      exact Option.noConfusion (Aeneas.Std.Result.ok_injective hwithdraw)
    | some z =>
      have hz : z.val = tokens.val * pool'.total_lamports.val := by
        have hspec := Aeneas.Std.U128.checked_mul_bv_spec
          (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 tokens)
          (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool'.total_lamports)
        simp only [hmul, Aeneas.Std.U64.cast_U128_val_eq] at hspec
        exact hspec.2.1
      simp only [hmul, Aeneas.Std.bind_ok] at hwithdraw
      split at hwithdraw
      · -- below one lamport: out = 0
        left
        have hout : out = 0#u64 := by
          have h1 : some (0#u64) = some out := Aeneas.Std.Result.ok_injective hwithdraw
          exact (Option.some.inj h1).symm
        rw [hout]
        rfl
      · split at hwithdraw
        · -- zero denominator: out = 0
          left
          have hout : out = 0#u64 := by
            have h1 : some (0#u64) = some out := Aeneas.Std.Result.ok_injective hwithdraw
            exact (Option.some.inj h1).symm
          rw [hout]
          rfl
        · cases hdiv : Aeneas.Std.U128.checked_div z
            (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool'.pool_token_supply) with
          | none =>
            simp only [hdiv, Aeneas.Std.bind_ok,
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at hwithdraw
            exact Option.noConfusion (Aeneas.Std.Result.ok_injective hwithdraw)
          | some w =>
            have hw : w.val = z.val / pool'.pool_token_supply.val := by
              have hspec := Aeneas.Std.U128.checked_div_bv_spec z
                (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool'.pool_token_supply)
              simp only [hdiv, Aeneas.Std.U64.cast_U128_val_eq] at hspec
              exact hspec.2.1
            simp only [hdiv, Aeneas.Std.bind_ok,
              U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
              Aeneas.Std.core.num.tryFromUScalar,
              Aeneas.Std.UScalar.max_UScalarTy_U64_eq] at hwithdraw
            split at hwithdraw
            · rename_i hle
              simp only [Aeneas.Std.bind_ok, core.result.Result.ok] at hwithdraw
              right
              have htok : out = Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 w := by
                have h1 : some (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 w) = some out :=
                  Aeneas.Std.Result.ok_injective hwithdraw
                exact (Option.some.inj h1).symm
              have hcast : (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 w).val = w.val := by
                rw [Aeneas.Std.UScalar.cast_val_eq, Aeneas.Std.UScalarTy.U64_numBits_eq]
                apply Nat.mod_eq_of_lt
                rw [Aeneas.Std.U64.max_eq] at hle
                omega
              rw [htok, hcast, hw, hz]
            · simp only [Aeneas.Std.bind_ok, core.result.Result.ok] at hwithdraw
              exact Option.noConfusion (Aeneas.Std.Result.ok_injective hwithdraw)
  -- (2) Deposit, one-for-one case: total = 0 (Nat).
  have hK0 : pool.total_lamports.val = 0 → tokens.val = lamports.val := by
    intro hT
    have hT64 : pool.total_lamports = 0#u64 := by
      rw [Aeneas.Std.UScalar.eq_equiv]
      first | exact hT | simpa using hT
    simp only [spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit,
      Aeneas.Std.lift, Aeneas.Std.bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.result.Result.ok,
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
      Aeneas.Std.core.num.tryFromUScalar] at hdeposit
    rw [if_pos hT64] at hdeposit
    have h1 : some lamports = some tokens := Aeneas.Std.Result.ok_injective hdeposit
    exact (congrArg (fun x : Aeneas.Std.U64 => x.val) (Option.some.inj h1)).symm
  -- (3) Deposit, floor case: total ≠ 0 and supply ≠ 0 (Nat).
  have hKfloor : pool.total_lamports.val ≠ 0 → pool.pool_token_supply.val ≠ 0 →
      tokens.val = lamports.val * pool.pool_token_supply.val / pool.total_lamports.val := by
    intro hT hS
    have hT64 : pool.total_lamports ≠ 0#u64 := by
      rw [Aeneas.Std.UScalar.neq_to_neq_val]
      first | exact hT | simpa using hT
    have hS64 : pool.pool_token_supply ≠ 0#u64 := by
      rw [Aeneas.Std.UScalar.neq_to_neq_val]
      first | exact hS | simpa using hS
    simp only [spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit,
      Aeneas.Std.lift, Aeneas.Std.bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.result.Result.ok,
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
      Aeneas.Std.core.num.tryFromUScalar] at hdeposit
    rw [if_neg hT64, if_neg hS64] at hdeposit
    cases hmul : Aeneas.Std.U128.checked_mul
        (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 lamports)
        (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool.pool_token_supply) with
    | none =>
      simp only [hmul, Aeneas.Std.bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at hdeposit
      exact Option.noConfusion (Aeneas.Std.Result.ok_injective hdeposit)
    | some z =>
      have hz : z.val = lamports.val * pool.pool_token_supply.val := by
        have hspec := Aeneas.Std.U128.checked_mul_bv_spec
          (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 lamports)
          (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool.pool_token_supply)
        simp only [hmul, Aeneas.Std.U64.cast_U128_val_eq] at hspec
        exact hspec.2.1
      simp only [hmul, Aeneas.Std.bind_ok] at hdeposit
      cases hdiv : Aeneas.Std.U128.checked_div z
          (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool.total_lamports) with
      | none =>
        simp only [hdiv, Aeneas.Std.bind_ok,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at hdeposit
        exact Option.noConfusion (Aeneas.Std.Result.ok_injective hdeposit)
      | some w =>
        have hw : w.val = z.val / pool.total_lamports.val := by
          have hspec := Aeneas.Std.U128.checked_div_bv_spec z
            (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool.total_lamports)
          simp only [hdiv, Aeneas.Std.U64.cast_U128_val_eq] at hspec
          exact hspec.2.1
        simp only [hdiv, Aeneas.Std.bind_ok,
          U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
          Aeneas.Std.core.num.tryFromUScalar,
          Aeneas.Std.UScalar.max_UScalarTy_U64_eq] at hdeposit
        split at hdeposit
        · rename_i hle
          simp only [Aeneas.Std.bind_ok, core.result.Result.ok] at hdeposit
          have htok : tokens = Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 w := by
            have h1 : some (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 w) = some tokens :=
              Aeneas.Std.Result.ok_injective hdeposit
            exact (Option.some.inj h1).symm
          have hcast : (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 w).val = w.val := by
            rw [Aeneas.Std.UScalar.cast_val_eq, Aeneas.Std.UScalarTy.U64_numBits_eq]
            apply Nat.mod_eq_of_lt
            rw [Aeneas.Std.U64.max_eq] at hle
            omega
          rw [htok, hcast, hw, hz]
        · simp only [Aeneas.Std.bind_ok, core.result.Result.ok] at hdeposit
          exact Option.noConfusion (Aeneas.Std.Result.ok_injective hdeposit)
  -- (4) Pure Nat arithmetic.
  by_cases hT : pool.total_lamports.val = 0
  · have hK : tokens.val = lamports.val := hK0 hT
    rcases hwd with hO | hO
    · omega
    · rw [hO, hK]
      apply Nat.div_le_of_le_mul
      calc lamports.val * pool'.total_lamports.val
          = lamports.val * lamports.val := by rw [hlamports, hT]; simp
        _ ≤ lamports.val * pool'.pool_token_supply.val :=
            Nat.mul_le_mul_left _ (by rw [hsupply, hK]; exact Nat.le_add_left _ _)
        _ = pool'.pool_token_supply.val * lamports.val := Nat.mul_comm _ _
  · have hS : pool.pool_token_supply.val ≠ 0 := fun h => hT (hempty h)
    have hK : tokens.val =
        lamports.val * pool.pool_token_supply.val / pool.total_lamports.val := hKfloor hT hS
    have hKT : tokens.val * pool.total_lamports.val ≤
        lamports.val * pool.pool_token_supply.val := by
      rw [hK]
      exact Nat.div_mul_le_self _ _
    rcases hwd with hO | hO
    · omega
    · rw [hO]
      apply Nat.div_le_of_le_mul
      calc tokens.val * pool'.total_lamports.val
          = tokens.val * pool.total_lamports.val + tokens.val * lamports.val := by
            rw [hlamports]; ring
        _ ≤ lamports.val * pool.pool_token_supply.val + tokens.val * lamports.val :=
            Nat.add_le_add_right hKT _
        _ = lamports.val * pool'.pool_token_supply.val := by
            rw [hsupply]; ring
        _ = pool'.pool_token_supply.val * lamports.val := Nat.mul_comm _ _
