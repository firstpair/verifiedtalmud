import VerifiedTalmud.Catalog

namespace Talmud.CommandCountWindow
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:3:6.
MODELING: Restrict Johanan's eighteen correspondences by the supplied Aholiab boundary. Earlier mentions are a variable, without claiming any independent count. -/

def window (p : Person) (earlier : Nat) (inside : Nat) (whole : Nat) := p=«rabbi-yochanan-b-napacha» ∧ inside=18 ∧ whole=earlier+inside

theorem unrestrictedMatch (earlier : Nat) (inside : Nat) (whole : Nat) : window «rabbi-yochanan-b-napacha» earlier inside whole → (whole=18 ↔ earlier=0) := by
  unfold window at *
  grind

theorem compensation (earlier : Nat) (inside : Nat) (whole : Nat) : window «rabbi-yochanan-b-napacha» earlier inside whole → ∀ retained, retained≤inside → earlier+retained=18 → inside-retained=earlier := by
  unfold window at *
  grind

end Talmud.CommandCountWindow
