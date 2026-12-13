import VerifiedTalmud.Catalog

namespace Talmud.AppeasementVow
open Catalog
set_option autoImplicit false

def fulfilled (p : Person) (r s : Prop) (d : Nat) := p=«rav-yosef-b-chiyya» ∧ d≤30 ∧ (r ∨ s)

theorem split (s : Prop) (d : Nat) : (fulfilled «rav-yosef-b-chiyya» True s d ∧ ¬fulfilled «rav-yosef-b-chiyya» False s d) ↔ d≤30 ∧ ¬s := by
  unfold fulfilled at *
  grind

theorem infer (r s : Prop) (d : Nat) (h : fulfilled «rav-yosef-b-chiyya» r s d) (k : ¬s) : r ∧ d≤30 ∧ ¬fulfilled «rav-yosef-b-chiyya» r s (d+31) := by
  unfold fulfilled at *
  grind

end Talmud.AppeasementVow
