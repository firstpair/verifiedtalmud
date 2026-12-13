import VerifiedTalmud.Catalog

namespace Talmud.BundledSamples
open Catalog

/- SOURCE: Eruvin 97a:7–14.
MODELING: For Rav’s single supplier count the two permitted sample compositions. Multiple suppliers and Rabbi’s distinct two-item test are not pooled. -/

def sample (p : Person) (arm head : Nat) :=
 p=rav ∧ ((arm=2 ∧ head=1) ∨ (arm=1 ∧ head=2))

theorem both (a h : Nat) : sample rav a h ↔ 0<a ∧ 0<h ∧ a+h=3 := by
  unfold sample at *
  grind

theorem balanced (a b c d : Nat) (h : sample rav a b) (k : sample rav c d) : a+c=b+d ↔ a≠c := by
  unfold sample at *
  grind

end Talmud.BundledSamples
