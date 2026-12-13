import SplStakePoolCore
open Aeneas Aeneas.Std Result

theorem aux_checked_mul_iff {ty} (x y : UScalar ty) (o : Option (UScalar ty)) :
    core.num.checked_mul_UScalar x y = o ↔
    (match o with | some z => x.val * y.val ≤ UScalar.max ty ∧ z.val = x.val * y.val | none => UScalar.max ty < x.val * y.val) := by
  have h := core.num.checked_mul_UScalar_bv_spec x y
  cases hc : core.num.checked_mul_UScalar x y <;> cases o <;> simp only [hc] at h <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem aux_checked_div_iff {ty} (x y : UScalar ty) (o : Option (UScalar ty)) :
    core.num.checked_div_UScalar x y = o ↔
    (match o with | some z => 0 < y.val ∧ z.val = x.val / y.val | none => y.val = 0) := by
  have h := core.num.checked_div_UScalar_bv_spec x y
  cases hc : core.num.checked_div_UScalar x y <;> cases o <;> simp only [hc] at h <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem aux_cast_u64_val (x : U128) (h : x.val ≤ UScalar.max UScalarTy.U64) :
    (UScalar.cast UScalarTy.U64 x).val = x.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, UScalar.max_UScalarTy_U64_eq, U64.max_eq] at *
  omega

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
  have hdep : (tokens.val = lamports.val ∧
        (pool.total_lamports.val = 0 ∨ pool.pool_token_supply.val = 0)) ∨
      (0 < pool.total_lamports.val ∧ 0 < pool.pool_token_supply.val ∧
        tokens.val = lamports.val * pool.pool_token_supply.val / pool.total_lamports.val) := by
    simp only [spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit,
      U128.checked_mul, U128.checked_div, lift, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.result.Result.ok,
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
      core.num.tryFromUScalar] at hdeposit
    all_goals (repeat' split at hdeposit)
    all_goals (try simp only [bind_ok] at hdeposit)
    all_goals (repeat' split at hdeposit)
    all_goals (try simp only [bind_ok] at hdeposit)
    all_goals (repeat' split at hdeposit)
    all_goals simp only [bind_ok, aux_checked_mul_iff, aux_checked_div_iff,
      UScalar.cast_val_mod_pow_greater_numBits_eq, UScalarTy.U64_numBits_eq,
      UScalarTy.U128_numBits_eq, UScalar.eq_equiv, UScalar.lt_equiv,
      UScalar.ofNatCore_val_eq, UScalar.ofNat, reduceCtorEq, Option.some.injEq,
      Result.ok.injEq] at *
    all_goals (try simp only [U64.cast_U128_val_eq] at *)
    all_goals (first | omega |
      (rw [aux_cast_u64_val _ (by assumption)] at hdeposit; simp_all; omega))
  have hwith : out.val = 0 ∨
      (0 < pool'.pool_token_supply.val ∧
        out.val = tokens.val * pool'.total_lamports.val / pool'.pool_token_supply.val) := by
    simp only [spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount,
      U128.checked_mul, U128.checked_div, lift, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.result.Result.ok,
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
      core.num.tryFromUScalar] at hwithdraw
    all_goals (repeat' split at hwithdraw)
    all_goals (try simp only [bind_ok] at hwithdraw)
    all_goals (repeat' split at hwithdraw)
    all_goals (try simp only [bind_ok] at hwithdraw)
    all_goals (repeat' split at hwithdraw)
    all_goals simp only [bind_ok, aux_checked_mul_iff, aux_checked_div_iff,
      UScalar.eq_equiv, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, UScalar.ofNat,
      reduceCtorEq, Option.some.injEq, Result.ok.injEq] at *
    all_goals (try simp only [U64.cast_U128_val_eq] at *)
    all_goals (first | omega |
      (rw [aux_cast_u64_val _ (by assumption)] at hwithdraw; simp_all))
  have key : tokens.val * pool'.total_lamports.val ≤
      lamports.val * pool'.pool_token_supply.val := by
    rw [hlamports, hsupply]
    rcases hdep with ⟨htok, hcase⟩ | ⟨hT, hS, htok⟩
    · have hT0 : pool.total_lamports.val = 0 := by
        rcases hcase with h | h
        · exact h
        · exact hempty h
      rw [htok, hT0]
      simp only [zero_add]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    · have hle : tokens.val * pool.total_lamports.val ≤
          lamports.val * pool.pool_token_supply.val := by
        rw [htok]
        exact Nat.div_mul_le_self _ _
      have e1 : tokens.val * (pool.total_lamports.val + lamports.val) =
          tokens.val * pool.total_lamports.val + tokens.val * lamports.val := by ring
      have e2 : lamports.val * (pool.pool_token_supply.val + tokens.val) =
          lamports.val * pool.pool_token_supply.val + tokens.val * lamports.val := by ring
      rw [e1, e2]
      exact Nat.add_le_add_right hle _
  rcases hwith with hout | ⟨hS', hout⟩
  · omega
  · have hle : out.val * pool'.pool_token_supply.val ≤
        tokens.val * pool'.total_lamports.val := by
      rw [hout]
      exact Nat.div_mul_le_self _ _
    have hle2 : out.val * pool'.pool_token_supply.val ≤
        lamports.val * pool'.pool_token_supply.val := le_trans hle key
    exact Nat.le_of_mul_le_mul_right hle2 hS'
