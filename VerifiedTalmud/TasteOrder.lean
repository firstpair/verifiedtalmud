import VerifiedTalmud.Catalog

namespace Talmud.TasteOrder
open Catalog
set_option autoImplicit false

def forbid (p : Person) (l t : Prop) := (p=«rabbi-eliezer-b-hyrcanus» ∧ l) ∨ (p=«rabbi-yochanan-b-napacha» ∧ t)

theorem disagree (l t : Prop) : (¬(forbid «rabbi-eliezer-b-hyrcanus» l t ↔ forbid «rabbi-yochanan-b-napacha» l t)) ↔ (l ↔ ¬t) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold forbid at *
  grind

theorem exchange (l t : Prop) : (forbid «rabbi-yochanan-b-napacha» l t ↔ forbid «rabbi-yochanan-b-napacha» (¬l) t) ∧ (forbid «rabbi-eliezer-b-hyrcanus» l t ↔ ¬forbid «rabbi-eliezer-b-hyrcanus» (¬l) t) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold forbid at *
  grind

end Talmud.TasteOrder
