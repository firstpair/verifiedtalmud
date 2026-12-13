import VerifiedTalmud.Catalog

namespace Talmud.OliveReadings
open Catalog

/- SOURCE: Jerusalem Talmud Peah 7:2:1–5.
MODELING: Compare evidentiary support for Johanan and Eleazar from the two mutually exclusive formulations. Treat the additional recognition baraita as independent support for Johanan without deciding the law. -/

def support (p : Person) (standing recognition : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (¬standing ∨ recognition)) ∨ (p=«rabbi-elazar-b-pedat» ∧ standing)

theorem both (s r : Prop) : support «rabbi-yochanan-b-napacha» s r ∧ support «rabbi-elazar-b-pedat» s r ↔ s ∧ r := by
  have ne : «rabbi-yochanan-b-napacha»≠«rabbi-elazar-b-pedat» := by decide
  unfold support; grind

theorem robust (r : Prop) : (∀ s, support «rabbi-yochanan-b-napacha» s r) ↔ r := by
  have ne : «rabbi-yochanan-b-napacha»≠«rabbi-elazar-b-pedat» := by decide
  unfold support
  constructor
  · intro h; specialize h True; grind
  · grind

end Talmud.OliveReadings
