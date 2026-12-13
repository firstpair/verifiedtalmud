import VerifiedTalmud.Catalog

namespace Talmud.SquareThreshold
open Catalog

/- SOURCE: Eruvin 51a:15.
MODELING: Use the Euclidean diagonal interpretation in the English witness. Compare squared lengths in whole cubits or half cubits. Reaching the diagonal is only the distance condition. -/

def reaches (p : Person) (ticksPerCubit n : Nat) :=
  p=«rav-aha-b-yaakov» ∧ 32*ticksPerCubit*ticksPerCubit≤n*n

theorem whole (n : Nat) : reaches «rav-aha-b-yaakov» 1 n ↔ 6≤n := by
  simp [reaches]
  constructor
  · intro h; apply Classical.byContradiction; intro hn; have := Nat.mul_le_mul (show n≤5 by omega) (show n≤5 by omega); omega
  · intro h; have := Nat.mul_le_mul h h; omega

theorem half (n : Nat) : reaches «rav-aha-b-yaakov» 2 n ↔ 12≤n := by
  simp [reaches]
  constructor
  · intro h; apply Classical.byContradiction; intro hn; have := Nat.mul_le_mul (show n≤11 by omega) (show n≤11 by omega); omega
  · intro h; have := Nat.mul_le_mul h h; omega

end Talmud.SquareThreshold
