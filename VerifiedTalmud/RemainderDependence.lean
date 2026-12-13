import VerifiedTalmud.Catalog

namespace Talmud.RemainderDependence
open Catalog
set_option autoImplicit false

def validity (p : Person) (f r : Prop) := (r → f) ∧ (p=«rabbi-eliezer-b-hyrcanus» ∨ p=«rabbi-yehoshua-b-hananyah» ∧ (f → r))

theorem difference (f r : Prop) : (validity «rabbi-eliezer-b-hyrcanus» f r ∧ ¬validity «rabbi-yehoshua-b-hananyah» f r) ↔ f ∧ ¬r := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold validity at *
  grind

theorem shared (f r : Prop) : (validity «rabbi-eliezer-b-hyrcanus» f r ∧ validity «rabbi-yehoshua-b-hananyah» f r) ↔ (f ↔ r) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold validity at *
  grind

end Talmud.RemainderDependence
