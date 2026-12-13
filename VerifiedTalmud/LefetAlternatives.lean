import VerifiedTalmud.Catalog

namespace Talmud.LefetAlternatives
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 6:1:9.
MODELING: Keep both distributions of the past and future readings among the named disputants. No attribution of either reading to a specific side. -/

def pairing (p : Person) (hinenaPast : Prop) (samuelPast : Prop) := p=«rebbi-hinena-b-isaac» ∧ (hinenaPast ∨ samuelPast) ∧ ¬(hinenaPast ∧ samuelPast)

theorem reconstruction (hinenaPast : Prop) (samuelPast : Prop) : pairing «rebbi-hinena-b-isaac» hinenaPast samuelPast → (hinenaPast ↔ ¬samuelPast) := by
  unfold pairing at *
  grind

theorem invariance (hinenaPast : Prop) (samuelPast : Prop) : pairing «rebbi-hinena-b-isaac» hinenaPast samuelPast ↔ pairing «rebbi-hinena-b-isaac» samuelPast hinenaPast := by
  unfold pairing at *
  grind

end Talmud.LefetAlternatives
