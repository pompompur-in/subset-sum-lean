import Submission.Fast.Numbers.TimeMain
import Submission.Fast.HL.SuAll
import Submission.Fast.HL.BrTop

/-!
# The time-bound copies agree with the machine's cost bounds

`tmTgTB` is `tgTB`, `tmMain` is the cost of `sp_main` with `spK` and the chosen parameters, and `brT n = B₀ + 23 n`.
-/

open SS.Fast.Impl.HL SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Numbers

theorem tm_dcF_eq (m : ℕ) : dcF m = tmDcF m := rfl

theorem tm_tgTB_eq (q d n L N K Kb Lc CL HB m h Ka Lc2 R Ntr Cout Fmax : ℕ) :
    tgTB q d n L N K Kb Lc CL HB m h Ka Lc2 R Ntr Cout Fmax =
      tmTgTB q d n L N K Kb Lc CL HB m h Ka Lc2 R Ntr Cout Fmax := rfl

/-- The `SuK` of the chosen parameters. -/
def tmK (n W1 W2 : ℕ) : SuK :=
  spK (par n) (tmF n) (tmL n) (tmKb n) (tmLc n) (tmHB n) W1 W2 (tmLc2 n) (tmRt n) (tmFmax n)

/-- `sp_main`'s cost, with `p = par n`, `k = tmK n W1 W2`, prelim cap `cap0`, `R = tmR0 n`, `Cout = tmCout n`. -/
theorem tm_main_eq (n W1 W2 : ℕ) :
    let p := par n
    let k := tmK n W1 W2
    (17 * n + 10 * p.Kp + 40) * (n / 2) + 6 * n + 10 + ((58 * p.cap0 + 27) * n * 2 + 36 * p.cap0 + 42) + 4 +
        ((10 * p.Kv + 13) * n + 5) + 2 + (p.K0 * (40 * tmR0 n + 63) + (38 * n + 21) + (n * p.Nv + 1) *
          ((8 + tgTB p.q p.d n k.L k.N k.K k.Kb k.Lc k.CL k.HB k.m k.h k.Ka k.Lc2 k.R k.Ntr (tmCout n) k.Fmax) + 9)
          + 40) = tmMain n := rfl

theorem tm_brT_eq (n : ℕ) : brT n = (SS.Fast.Impl.brPL + cc SS.Fast.Impl.brS + 30) + 23 * n := by unfold brT; omega

end SS.Fast.Numbers
