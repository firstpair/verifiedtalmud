import VerifiedTalmud.Catalog

namespace Talmud.RefusalBundle
open Catalog
set_option autoImplicit false

def rights (p : Person) (e i r : Prop) := r ∧ (p=«rabbi-eliezer-b-hyrcanus» ∧ ¬e ∧ ¬i ∨ p=«rabbi-yehoshua-b-hananyah» ∧ e ∧ i)

theorem linked (e i r : Prop) (h : rights «rabbi-eliezer-b-hyrcanus» e i r ∨ rights «rabbi-yehoshua-b-hananyah» e i r) : r ∧ (e ↔ i) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold rights at *
  grind

theorem missing (e i r : Prop) (h : rights «rabbi-eliezer-b-hyrcanus» e i r ∨ rights «rabbi-yehoshua-b-hananyah» e i r) (x : ¬i) : rights «rabbi-eliezer-b-hyrcanus» e i r ∧ ¬rights «rabbi-yehoshua-b-hananyah» e i r := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold rights at *
  grind

end Talmud.RefusalBundle
