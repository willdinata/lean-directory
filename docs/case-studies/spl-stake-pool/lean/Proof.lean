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
  -- (1) Withdrawal, in Nat terms: either out = 0 (the below-one-lamport
  --     branch, or the zero-denominator branch), or out is the floor
  --     quotient tokens * total' / supply'.
  have hwd : out.val = 0 ∨
      out.val = tokens.val * pool'.total_lamports.val / pool'.pool_token_supply.val := by
    simp [spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount,
      Aeneas.Std.U128.checked_mul_bv_spec, Aeneas.Std.U128.checked_div_bv_spec,
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
      Aeneas.Std.core.num.tryFromUScalar] at hwithdraw
    split_ifs at hwithdraw <;> simp_all
  -- (2) Deposit, by cases on whether the pool's total is empty.
  by_cases hT : pool.total_lamports.val = 0
  · -- Empty total: the deposit branch is one-for-one, tokens = lamports.
    have hT64 : pool.total_lamports = 0#u64 := by simpa using hT
    have hK : tokens.val = lamports.val := by
      simp [spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit, hT64] at hdeposit
      first
        | exact hdeposit
        | exact congrArg (fun x : Aeneas.Std.U64 => x.val) hdeposit
        | exact (congrArg (fun x : Aeneas.Std.U64 => x.val) hdeposit).symm
    rcases hwd with hO | hO
    · omega
    · -- out = lamports * total' / supply', total' = lamports, and
      -- lamports * lamports ≤ lamports * supply' since lamports ≤ supply'.
      rw [hO, hK]
      apply Nat.div_le_of_le_mul
      calc lamports.val * pool'.total_lamports.val
          = lamports.val * lamports.val := by rw [hlamports, hT]; simp
        _ ≤ lamports.val * pool'.pool_token_supply.val := by
            apply mul_le_mul_left'
            rw [hsupply, hK]
            exact Nat.le_add_left _ _
  · -- Non-empty total: supply cannot be 0, or hempty would force total = 0.
    have hS : pool.pool_token_supply.val ≠ 0 := by
      intro h
      exact hT (hempty h)
    have hS64 : pool.pool_token_supply ≠ 0#u64 := by simpa using hS
    have hT64 : pool.total_lamports ≠ 0#u64 := by simpa using hT
    -- Floor case: tokens = lamports * supply / total (Nat floor division).
    have hK : tokens.val =
        lamports.val * pool.pool_token_supply.val / pool.total_lamports.val := by
      simp [spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit, hT64, hS64,
        Aeneas.Std.U128.checked_mul_bv_spec, Aeneas.Std.U128.checked_div_bv_spec,
        U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
        Aeneas.Std.core.num.tryFromUScalar] at hdeposit
      first
        | exact hdeposit
        | exact congrArg (fun x : Aeneas.Std.U64 => x.val) hdeposit
        | exact (congrArg (fun x : Aeneas.Std.U64 => x.val) hdeposit).symm
    -- Floor bound: tokens * total ≤ lamports * supply.
    have hKT : tokens.val * pool.total_lamports.val ≤
        lamports.val * pool.pool_token_supply.val := by
      rw [hK]
      exact Nat.div_mul_le_self _ _
    rcases hwd with hO | hO
    · omega
    · -- out = tokens * total' / supply', and
      -- tokens * total' = tokens * total + tokens * lamports
      --               ≤ lamports * supply + tokens * lamports
      --               = lamports * supply'.
      rw [hO]
      apply Nat.div_le_of_le_mul
      calc tokens.val * pool'.total_lamports.val
          = tokens.val * pool.total_lamports.val + tokens.val * lamports.val := by
            rw [hlamports]; ring
        _ ≤ lamports.val * pool.pool_token_supply.val + tokens.val * lamports.val :=
            Nat.add_le_add_right hKT _
        _ = lamports.val * pool'.pool_token_supply.val := by
            rw [hsupply]; ring
