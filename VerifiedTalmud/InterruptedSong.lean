import VerifiedTalmud.Catalog

namespace Talmud.InterruptedSong
open Catalog
set_option autoImplicit false

def song (p : Person) (t d l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ t ∧ (d → l) ∨ p=«rabbi-shimon-b-lakish» ∧ ¬t ∧ (d → l)

theorem reading (t d l : Prop) (x : song «rabbi-yochanan-b-napacha» t d l ∨ song «rabbi-shimon-b-lakish» t d l) (h : ¬l) : ¬d ∧ (t ↔ song «rabbi-yochanan-b-napacha» t d l) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold song at *
  grind

theorem evidence (d l : Prop) : (song «rabbi-yochanan-b-napacha» True d l ∧ song «rabbi-shimon-b-lakish» False d l) ↔ (d → l) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold song at *
  grind

end Talmud.InterruptedSong
