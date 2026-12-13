import VerifiedTalmud.Catalog

namespace Talmud.SongVariants
open Catalog
set_option autoImplicit false

def song (p : Person) (e i : Prop) := p=«rabbi-meir» ∧ e ∧ ¬i ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬e ∧ i

theorem source (e i : Prop) (h : song «rabbi-meir» e i ∨ song «rabbi-yochanan-b-napacha» e i) : (e ↔ song «rabbi-meir» e i) ∧ (i ↔ ¬e) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold song at *
  grind

theorem swap (e i : Prop) (h : song «rabbi-meir» e i) : song «rabbi-yochanan-b-napacha» i e ∧ ¬song «rabbi-yochanan-b-napacha» e i := by
  have distinct : «rabbi-meir» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold song at *
  grind

end Talmud.SongVariants
