import VerifiedTalmud.Catalog

namespace Talmud.CrumblingTests
open Catalog

/- SOURCE: Berakhot 25a:19–20.
MODELING: Take thrown and rolled as survival without crumbling in the two reports of Yohanan’s test for the dry material. Compare conditionally on throwing being at least as demanding. -/

def first (p : Person) (thrown : Prop) := p=«rabbi-yochanan-b-napacha» ∧ thrown

def other (p : Person) (rolled : Prop) := p=«rabbi-yochanan-b-napacha» ∧ rolled

theorem disagreementDirection (thrown : Prop) (rolled : Prop) : (thrown → rolled) → (¬(first «rabbi-yochanan-b-napacha» thrown ↔ other «rabbi-yochanan-b-napacha» rolled) ↔ rolled ∧ ¬thrown) := by
  unfold first other at *
  grind

theorem contraryObservation (thrown : Prop) (rolled : Prop) : first «rabbi-yochanan-b-napacha» thrown → ¬other «rabbi-yochanan-b-napacha» rolled → ¬(thrown → rolled) := by
  unfold first other at *
  grind

end Talmud.CrumblingTests
