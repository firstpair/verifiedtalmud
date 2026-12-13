import VerifiedTalmud.Catalog

namespace Talmud.CompetingWarnings
open Catalog
set_option autoImplicit false

def lesser (p : Person) (w h : Prop) := (p=«rabbi-yochanan-b-napacha» ∧ w) ∨ (p=«rabbi-shimon-b-lakish» ∧ w ∧ ¬h)

theorem split (w h : Prop) : (lesser «rabbi-yochanan-b-napacha» w h ∧ ¬ lesser «rabbi-shimon-b-lakish» w h) ↔ w ∧ h := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold lesser at *
  grind

theorem reject (w h : Prop) : (¬lesser «rabbi-yochanan-b-napacha» w h ∧ ¬lesser «rabbi-shimon-b-lakish» w h) ↔ ¬w := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold lesser at *
  grind

end Talmud.CompetingWarnings
