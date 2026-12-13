import VerifiedTalmud.Catalog

namespace Talmud.StudyOmission
open Catalog
set_option autoImplicit false

def homily (p : Person) (a t s : Prop) := (p=«rabbi-shimon-b-lakish» ∧ (t → ¬s)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (a → ¬t → s))

theorem joint (a t s : Prop) (h : homily «rabbi-shimon-b-lakish» a t s) (k : homily «rabbi-yochanan-b-napacha» a t s) (x : a) : (t ↔ ¬s) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold homily at *
  grind

theorem limit (a : Prop) : (homily «rabbi-shimon-b-lakish» a False False ∧ homily «rabbi-yochanan-b-napacha» a False False) ↔ ¬a := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold homily at *
  grind

end Talmud.StudyOmission
