import VerifiedTalmud.Catalog

namespace Talmud.RedemptionOpening
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:5:17–18.
MODELING: Johanan’s synagogue case removes the need for a fresh Hallel. Test a model in which adjacence to that recitation requires its actual repetition. -/

def report (p : Person) (heard : Prop) (fulfilled : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (heard → fulfilled)

def adjacency (fulfilled : Prop) (adjacent : Prop) (opens : Prop) := (fulfilled → ¬adjacent) ∧ (opens ↔ ¬adjacent)

theorem exception (heard : Prop) (fulfilled : Prop) (adjacent : Prop) (opens : Prop) : report «rabbi-yochanan-b-napacha» heard fulfilled → adjacency fulfilled adjacent opens → heard → opens := by
  unfold report adjacency at *
  grind

theorem diagnostic (heard : Prop) (fulfilled : Prop) (adjacent : Prop) (opens : Prop) : report «rabbi-yochanan-b-napacha» heard fulfilled → adjacency fulfilled adjacent opens → ¬opens → ¬fulfilled ∧ ¬heard := by
  unfold report adjacency at *
  grind

end Talmud.RedemptionOpening
