import VerifiedTalmud.Catalog

namespace Talmud.FestivalRepairs
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 1:2:3.
MODELING: Apply Phinehas’s distinction for Jeremiah’s objection to the cauldron. Treat the hammer restriction as an independent veto and set other work conditions aside. -/

def needRoute (communal : Prop) (needed : Prop) := communal ∨ needed

def permitted (p : Person) (communal : Prop) (needed : Prop) (hammer : Prop) := p=«rabbi-pinchas» ∧ (communal ∨ needed) ∧ ¬hammer

theorem independentObstacle (communal : Prop) (needed : Prop) (hammer : Prop) : needRoute communal needed → (¬permitted «rabbi-pinchas» communal needed hammer ↔ hammer) := by
  unfold needRoute permitted at *
  grind

theorem publicExtension (needed : Prop) (hammer : Prop) : permitted «rabbi-pinchas» True needed hammer ∧ ¬permitted «rabbi-pinchas» False needed hammer ↔ ¬needed ∧ ¬hammer := by
  unfold permitted at *
  grind

end Talmud.FestivalRepairs
