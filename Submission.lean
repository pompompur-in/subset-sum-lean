import Submission.Statement
import Submission.Fast.Main

/-!
Subset Sum in time O(2^(0.4941 n)) on the bigospeedrun.com word-RAM model.

A retune of the `0.49995` Lean formalization by 4latte and Chiikabu Labs
(with emre9690's sharper time analysis giving `0.49990477`), assisted by
Claude Duet by Anthropic. The algorithm follows the paper
«Subset Sum in Time O(2^0.49n)» (OpenAI, 4 October 2026); the alias block is
widened (Δ = 0.019), the block size is n/50, the score tables are
re-optimized, and the parameters are re-balanced (τ = 0.494) so that every
branch runs in time `2^(0.494 n + o(n))`.
-/

theorem Race.bound : BigOSpeedrun.SubsetSum.SolvedInTime ((4941 : Rat) / 10000) :=
  solved

#print axioms Race.bound
