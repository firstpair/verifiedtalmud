import VerifiedTalmud.Catalog

namespace Talmud.SealingFat
open Catalog
set_option autoImplicit false

def portion (p : Person) (f k r : Nat) := p=«rabbi-ammi» ∧ (k≤f ∧ k+r=f)

theorem difference (f k r : Nat) (x : portion «rabbi-ammi» f k r) : (0<r ↔ k<f) ∧ (r=0 ↔ k=f) := by
  unfold portion at *
  grind

theorem more (f k r d : Nat) (x : portion «rabbi-ammi» f k r) (h : d≤r) : portion «rabbi-ammi» f (k+d) (r-d) ∧ (k+d=f ↔ d=r) := by
  unfold portion at *
  grind

end Talmud.SealingFat
