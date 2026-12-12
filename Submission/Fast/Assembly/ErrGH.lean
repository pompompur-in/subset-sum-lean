import Submission.Fast.Numbers.NkTop
import Submission.Fast.Assembly.ErrOut

/-!
# `GH` at the precision `F = L = erL n` (Fork M)

`er_GH`: Fork K's `nk_GH` with `F = L = erL n = 8n/5` (the precision `er_main` needs) in place of
`F = 2(log n + 6)`, `L = log n + 6`.  `er_fix`: the fixed-point registers' word condition `2F + 6 ≤ w` and
`30L ≤ 2^F`, `L ≤ F`, `8 ≤ F` of `FixH`.
-/

open Finset SS.Fast.Checksum SS.Fast.Impl.HL SS.Fast.Det SS.Prob.Prog

namespace SS.Fast.Numbers

section
variable {n : ℕ}

theorem er_GH (hn : 2 ^ 100 ≤ n) (E : Impl.Env) (hw : 4 * n + 4 ≤ E.w) (hA1 : 1 ≤ E.A) (hA : E.A ≤ 2 ^ 12)
    {P : ℕ} (hP : P ∈ primeSet (par n).L0 (par n).k0) (e : Fin n ≃ Co (par n).q (par n).d (par n).s)
    (hlay : ∀ (j : Fin (par n).q) (i : Fin (par n).d), (e.symm (.inl (j, i))).val = j.val * (par n).d + i.val) :
    GH E P (par n).q (par n).d (par n).s n e (erL n) (erL n) (par n).Nc (par n).MM (par n).Kc n (nkLc n)
      (par n).capL (par n).capD (nkHB n) := by
  have hPb := nk_P n hn hP
  have hd := nk_d n hn
  have hq := nk_q n hn
  have hlog := nk_logn n hn
  have hqd := qd_le n
  have hR := nk_Rmax n hn
  have hCL := nk_capL n hn
  have hnP := nk_nPat n hn
  have hM3 := nk_M3 n hn
  have hCc := nk_Cc n hn
  have hdn : (par n).d ≤ 2 ^ n := le_trans (by omega) (nk_self n)
  have hqn : (par n).q ≤ 2 ^ n := le_trans (by omega) (nk_self n)
  have hnn := nk_self n
  have hd22 : (par n).d / 2 ^ 22 ≤ n := le_trans (Nat.div_le_self _ _) (by omega)
  have hd20 : (par n).d / 2 ^ 20 ≤ n := le_trans (Nat.div_le_self _ _) (by omega)
  have hCcn : Cc (par n).d ≤ 2 ^ n := nk_mono hCc hd22
  refine ⟨hlay, ?liw, ?lia, ?a512, ?aqd, ?aq, ?pP, ?bB, ?d2, by omega, ?w1, hA1, ?A1, ?Cw, ?CA, ?M3w, ?nPw, ?Sw,
    ?hdw, fun pt hV _ => nk_zB n hn hw hP pt hV, fun pt hV _ => nk_zK n hn hw hP pt hV,
    fun pt _ _ => nk_zR n hw pt, fun pt hV _ => nk_zH n hn hP pt hV, ?AL, ?AN, ?PLw, er_hD hn, ?CCw, ?Kbw,
    ?CLK, ?MM1, ?bML, ?bMw, ?Kw, ?Lcw, ?Nw, ?NA, ?MMw, ?Bd, ?CDw, ?CDL, ?N0⟩
  case liw => exact nk_pw (nk_nLI n hn) (by omega)
  case lia => exact nk_pwA hA (nk_succ (nk_nLI n hn)) (by omega)
  case a512 => exact nk_pwA hA (show 512 ≤ 2 ^ 9 by norm_num) (by omega)
  case aqd => exact nk_pwA hA (le_trans hqd hnn) (by omega)
  case aq => exact nk_pwA hA hqn (by omega)
  case pP =>
    have : 2 ^ 10 * (P * P + P) ≤ 2 ^ (10 + (5126 * n / 10000 + 5126 * n / 10000 + 1)) :=
      nk_mul (le_refl _) (nk_add (nk_mul hPb hPb) (nk_mono hPb (by omega)))
    exact nk_pw this (by omega)
  case bB =>
    rw [nn_par]
    have : 2 ^ 60 * ((n + 1) * ((par n).q * Cc (par n).d + 1)) ≤ 2 ^ (60 + ((n + 1) + (n + n + 1))) :=
      nk_mul (le_refl _) (nk_mul (nk_succ hnn) (nk_succ (nk_mul hqn hCcn)))
    exact nk_pw this (by omega)
  case d2 => omega
  case w1 => exact nk_pw (nk_mul (nk_succ hqn) (nk_succ hR)) (by omega)
  case A1 => exact nk_pwA hA (nk_succ (nk_mul hqn (nk_succ hR))) (by omega)
  case Cw => exact nk_pw (nk_mul (nk_succ hCL) (nk_succ hR)) (by omega)
  case CA =>
    have : 4 * (par n).capL + 4 ≤ 2 ^ (2 + (n / 2 + 8 + 1)) := by
      rw [show 4 * (par n).capL + 4 = 2 ^ 2 * ((par n).capL + 1) by ring]; exact nk_mul (le_refl _) (nk_succ hCL)
    exact nk_pwA hA this (by omega)
  case M3w => exact nk_pw hM3 (by omega)
  case nPw => exact nk_pw hnP (by omega)
  case Sw =>
    have h1 : (par n).q * Cc (par n).d ≤ 2 ^ (n + n) := nk_mul hqn hCcn
    have h2 : 2 ^ 25 * (par n).d ≤ 2 ^ (n + n) := nk_mono (nk_mul (le_refl (2 ^ 25)) hdn) (by omega)
    have h3 : 2 ^ 20 * (par n).d ≤ 2 ^ (n + n) := nk_mono (nk_mul (le_refl (2 ^ 20)) hdn) (by omega)
    have h4 : 545000 * (par n).d ≤ 2 ^ (n + n) :=
      nk_mono (nk_mul (show 545000 ≤ 2 ^ 20 by norm_num) hdn) (by omega)
    have h5 : Cc (par n).d ≤ 2 ^ (n + n) := nk_mono hCcn (by omega)
    have h8 : 8 * 2 ^ (n + n) ≤ 2 ^ (n + n + 3) := le_of_eq (by rw [pow_add 2 (n + n) 3]; ring)
    exact nk_pw (show _ ≤ 2 ^ (n + n + 3) by omega) (by omega)
  case hdw => exact nk_pw (nk_mul (le_refl (2 ^ 25)) hdn) (by omega)
  case AL => exact nk_pwA hA (le_trans (show erL n + 2 ≤ 2 * n by unfold erL; omega) (nk_self _)) (by omega)
  case AN => exact nk_pwA hA (nk_succ hnn) (by omega)
  case PLw => exact nk_pw (nk_mul hPb (le_refl (2 ^ erL n))) (by unfold erL; omega)
  case CCw => exact nk_pw (nk_mul hCL hCL) (by omega)
  case Kbw => exact nk_pw hnn (by omega)
  case CLK => exact nk_pw (nk_succ hCL) (by omega)
  case MM1 => rw [par_MM]; exact Nat.one_le_two_pow
  case bML => rw [par_MM]; unfold nkLc; have := bitsFor_le (show 1 ≤ 2 * n by omega) (le_refl (2 ^ (2 * n))); omega
  case bMw => rw [par_MM]; have := bitsFor_le (show 1 ≤ 2 * n by omega) (le_refl (2 ^ (2 * n))); omega
  case Kw => rw [par_Kc]; exact nk_pw hnn (by omega)
  case Lcw => unfold nkLc; exact nk_pw (show 2 * n + 1 ≤ 2 ^ (2 * n + 1) from nk_self _) (by omega)
  case Nw => rw [par_Nc]; exact nk_pw2 (le_refl _) (by omega)
  case NA => rw [par_Nc]; exact nk_pwA hA (nk_succ (le_refl _)) (by omega)
  case MMw => rw [par_MM]; exact nk_pw (le_refl _) (by omega)
  case Bd =>
    rw [par_Nc]
    have : 2 ^ (4930 * n / 10000 + 1) * ((par n).capL * (par n).capL * 2 ^ (erL n + 1)) ≤
        2 ^ (4930 * n / 10000 + 1 + ((n / 2 + 8 + (n / 2 + 8)) + (erL n + 1))) :=
      nk_mul (le_refl _) (nk_mul (nk_mul hCL hCL) (le_refl _))
    exact nk_pw2 this (by unfold erL; omega)
  case CDw => exact nk_pw (nk_capD n hn) (by omega)
  case CDL => rw [par_capD, par_capL]
  case N0 => rw [par_Nc]; positivity


theorem er_fix (hn : 2 ^ 100 ≤ n) (w : ℕ) (hw : 4 * n + 4 ≤ w) :
    8 ≤ erL n ∧ 30 * erL n ≤ 2 ^ erL n ∧ erL n ≤ erL n ∧ 2 * erL n + 6 ≤ w :=
  ⟨er_F8 hn, er_L30 hn, le_rfl, by unfold erL; omega⟩

/-- `SuNP.v_Pw` at `F = erL n`. -/
theorem er_vPw (hn : 2 ^ 100 ≤ n) (w : ℕ) (hw : 4 * n + 4 ≤ w) {P : ℕ}
    (hP : P ∈ primeSet (par n).L0 (par n).k0) :
    P * 2 ^ (erL n + dcF (n * nkFmax n)) < 2 ^ (w - 2) := by
  have hPb := nk_P n hn hP
  have hdc := nk_dcF (nk_nFmax hn)
  exact nk_pw2 (nk_mul hPb (le_refl (2 ^ (erL n + dcF (n * nkFmax n))))) (by unfold erL; omega)

end

end SS.Fast.Numbers
