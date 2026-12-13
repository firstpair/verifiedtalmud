import VerifiedTalmud.Catalog

namespace Talmud.ReversedReports
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 3:2:4.
MODELING: Two reports in Rav’s name. Each variable means following Judah in that domain rather than the other named authority. Leave Eliezer and Eleazar spellings open. -/

def first (p : Person) (divorce : Prop) (commercial : Prop) := p=rav ∧ divorce ∧ ¬commercial

def second (p : Person) (divorce : Prop) (commercial : Prop) := p=«rabbi-abba» ∧ ¬divorce ∧ commercial

theorem nonuniformity (divorce : Prop) (commercial : Prop) : first rav divorce commercial ∨ second «rabbi-abba» divorce commercial ↔ ¬(divorce ↔ commercial) := by
  unfold first second at *
  grind

theorem identifyReport (divorce : Prop) (commercial : Prop) : first rav divorce commercial ∨ second «rabbi-abba» divorce commercial → (first rav divorce commercial ↔ divorce) ∧ (second «rabbi-abba» divorce commercial ↔ ¬divorce) := by
  unfold first second at *
  grind

end Talmud.ReversedReports
