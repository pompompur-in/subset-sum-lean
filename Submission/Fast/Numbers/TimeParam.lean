import Submission.Fast.Numbers.TimeMain
import Submission.Fast.Prob.Subset

/-!
# Side conditions met by the chosen parameters

The numeric hypotheses of `GH` / `TgtPre` / `sp_main` that involve only the parameters chosen in `TimeCost`
(and not the word size): `hD`, `CLK`, `bML`, `CDL`, `n_bh`, `n_Lk`, `n_RB`, `n_capF`, `hRB`.
-/

open Filter Topology SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Numbers

/-- `hRB` of `sp_main` for `R = tmR0 n`. -/
theorem tm_RB0 (n : ℕ) : 2 ^ ((par n).L0 + (par n).k0) < (tmR0 n + 2) * (tmR0 n + 2) := by
  unfold tmR0
  set E := (par n).L0 + (par n).k0
  have h : 2 ^ E < 2 ^ (E / 2 + 1) * 2 ^ (E / 2 + 1) := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have : 2 ^ (E / 2 + 1) * 2 ^ (E / 2 + 1) ≤ (2 ^ (E / 2 + 1) + 2) * (2 ^ (E / 2 + 1) + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- `n_RB` of `TgtPre` for `R = tmRt n`. -/
theorem tm_RBt (n : ℕ) : 2 ^ ((par n).L' + (par n).k') < (tmRt n + 2) * (tmRt n + 2) := by
  unfold tmRt
  set E := (par n).L' + (par n).k'
  have h : 2 ^ E < 2 ^ (E / 2 + 1) * 2 ^ (E / 2 + 1) := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have : 2 ^ (E / 2 + 1) * 2 ^ (E / 2 + 1) ≤ (2 ^ (E / 2 + 1) + 2) * (2 ^ (E / 2 + 1) + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem tm_capF (n : ℕ) : (par n).Ntr * (par n).cap ≤ tmFmax n := le_refl _

theorem tm_Lk (n : ℕ) : (par n).L' + (par n).k' ≤ tmLc2 n + 1 := by unfold tmLc2; omega

theorem tm_bh (n : ℕ) : bitsFor ((par n).h + 1) ≤ tmLc2 n + 1 := by
  unfold bitsFor tmLc2
  have := tm_log2_le ((par n).h + 1 - 1)
  have : (par n).h ≤ n := by rw [par_h]; omega
  omega

theorem tm_bML (n : ℕ) : bitsFor (par n).MM ≤ tmLc n + 1 := by
  unfold bitsFor tmLc; rw [par_MM]
  by_cases h : 2 ^ (2 * n) - 1 = 0
  · rw [h]; simp
  · have h0 : 0 < 2 ^ (2 * n) := by positivity
    have := (Nat.log2_lt h).mpr (show 2 ^ (2 * n) - 1 < 2 ^ (2 * n) by omega)
    omega

theorem tm_CDL (n : ℕ) : (par n).capD ≤ (par n).capL := by rw [par_capD, par_capL]

/-- `capL ≤ 2^(tmAC n + 6)`. -/
theorem tm_CL_real (n : ℕ) (hn : n ≠ 0) : ((par n).capL : ℝ) ≤ (2 : ℝ) ^ (tmAC * n + 6) := by
  have hP := card_Pat_le n hn
  rw [SS.Fast.Det.card_Pat_eq] at hP
  unfold nPat at hP
  have hx : e45 * n + ((n / 2 ^ 20 + 1 : ℕ) : ℝ) +
      ((4940 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + n / dN n + 2 : ℕ) : ℝ) ≤ tmAC * n + 6 := by
    have h1 := Nat.cast_div_le (α := ℝ) (m := n) (n := 2 ^ 20)
    have h2 := Nat.cast_div_le (α := ℝ) (m := 4940 * n) (n := 10000)
    have h3 := Nat.cast_div_le (α := ℝ) (m := 4 * n) (n := 2 ^ 20)
    have h4 := tm_divd n
    push_cast at h1 h2 h3 ⊢
    have hn0 : (0 : ℝ) ≤ n := by positivity
    unfold tmAC
    rw [e45_eq]
    have : (1 : ℝ) / 2 ^ 45 * n + n / 2 ^ 55 ≤ 1 / 2 ^ 20 * n := by
      have : (1 : ℝ) / 2 ^ 45 + 1 / 2 ^ 55 ≤ 1 / 2 ^ 20 := by norm_num
      nlinarith
    nlinarith
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hx)
  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  rw [par_capL]
  rw [par_q, par_d] at hP
  push_cast at hP ⊢
  gcongr

/-- `CLK` of `GH` for `Kb = tmKb n`. -/
theorem tm_CLK (n : ℕ) (hn : n ≠ 0) : (par n).capL + 1 < 2 ^ tmKb n := by
  have h := tm_CL_real n hn
  have hle : (2 : ℝ) ^ (tmAC * n + 6) ≤ (2 : ℝ) ^ ((2 * n + 9 : ℕ) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold tmAC; push_cast
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  rw [Real.rpow_natCast] at hle
  have h2 : ((par n).capL : ℝ) ≤ ((2 ^ (2 * n + 9) : ℕ) : ℝ) := by push_cast; linarith
  have h3 : (par n).capL ≤ 2 ^ (2 * n + 9) := by exact_mod_cast h2
  unfold tmKb
  have hA : 2 ^ (2 * n + 10) = 2 * 2 ^ (2 * n + 9) := by rw [pow_succ]; ring
  have hB : 2 ≤ 2 ^ (2 * n + 9) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `hD` of `GH` for `L = tmL n`, `F = tmF n`. -/
theorem tm_hD (n : ℕ) :
    ((n : ℝ) + 1) * (30 * (tmL n : ℝ) / 2 ^ tmF n + 7 / 2 ^ tmL n + 4 / 2 ^ tmF n) ≤ 1 := by
  have hl : n + 1 ≤ 2 * 2 ^ Nat.log2 n := by
    have := (Nat.lt_log2_self (n := n)); rw [pow_succ] at this; omega
  set l := Nat.log2 n
  have hLl : tmL n = l + 6 := rfl
  have hFL : tmF n = 2 * tmL n + 10 := rfl
  set X : ℝ := (2 : ℝ) ^ tmL n with hX
  have hXpos : 0 < X := by positivity
  have hX1 : 32 * ((n : ℝ) + 1) ≤ X := by
    have : ((n + 1 : ℕ) : ℝ) ≤ ((2 * 2 ^ l : ℕ) : ℝ) := by exact_mod_cast hl
    push_cast at this
    rw [hX, hLl, pow_add]; norm_num; nlinarith
  have hX2 : (tmL n : ℝ) ≤ X := by
    have : tmL n < 2 ^ tmL n := Nat.lt_two_pow_self
    have : ((tmL n : ℕ) : ℝ) ≤ ((2 ^ tmL n : ℕ) : ℝ) := by exact_mod_cast this.le
    push_cast at this; exact this
  have hF : (2 : ℝ) ^ tmF n = 1024 * X ^ 2 := by
    rw [hFL, hX, pow_add, mul_comm 2 (tmL n), pow_mul]; norm_num; ring
  rw [hF]
  have hn0 : (0 : ℝ) ≤ n + 1 := by positivity
  have hL0 : (0 : ℝ) ≤ tmL n := by positivity
  have e : ((n : ℝ) + 1) * (30 * (tmL n : ℝ) / (1024 * X ^ 2) + 7 / X + 4 / (1024 * X ^ 2)) =
      (30 * ((((n : ℝ) + 1) / X) * ((tmL n : ℝ) / X)) + 4 * ((((n : ℝ) + 1) / X) / X)) / 1024 +
        7 * (((n : ℝ) + 1) / X) := by
    field_simp; ring
  rw [e]
  have h1 : ((n : ℝ) + 1) / X ≤ 1 / 32 := by rw [div_le_iff₀ hXpos]; linarith
  have h2 : (tmL n : ℝ) / X ≤ 1 := by rw [div_le_iff₀ hXpos]; linarith
  have h3 : 1 / X ≤ 1 := by rw [div_le_iff₀ hXpos]; nlinarith
  have h0a : 0 ≤ ((n : ℝ) + 1) / X := by positivity
  have h0b : 0 ≤ (tmL n : ℝ) / X := by positivity
  have h4 : ((n : ℝ) + 1) / X / X ≤ 1 / 32 := by
    calc ((n : ℝ) + 1) / X / X = (((n : ℝ) + 1) / X) * (1 / X) := by ring
      _ ≤ 1 / 32 * 1 := mul_le_mul h1 h3 (by positivity) (by norm_num)
      _ = _ := by ring
  have hp : (((n : ℝ) + 1) / X) * ((tmL n : ℝ) / X) ≤ 1 / 32 := by
    have := mul_le_mul h1 h2 h0b (by norm_num); linarith
  linarith

end SS.Fast.Numbers
