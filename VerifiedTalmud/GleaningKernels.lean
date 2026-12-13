import VerifiedTalmud.Catalog

namespace Talmud.GleaningKernels
open Catalog

/- SOURCE: Jerusalem Talmud Peah 7:3:6.
MODELING: Use Simon's reason for Yehuda's distinction within the domain of two or more kernels. The passage does not settle the single-kernel case here. -/

def bunch (p : Person) (kernels : Nat) := p=«rabbi-simon» ∧ 3<kernels

def gleaning (kernels : Nat) := kernels=2 ∨ kernels=3

theorem partitionFromTwo (kernels : Nat) : 2≤kernels → (gleaning kernels ↔ ¬bunch «rabbi-simon» kernels) := by
  unfold bunch gleaning at *
  grind

theorem minimalIncrease (kernels : Nat) (extra : Nat) : gleaning kernels → (bunch «rabbi-simon» (kernels+extra) ↔ 4-kernels≤extra) := by
  unfold bunch gleaning at *
  grind

end Talmud.GleaningKernels
