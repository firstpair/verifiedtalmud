import VerifiedTalmud.Catalog

namespace Talmud.WineAndScholar
open Catalog

/- SOURCE: Berakhot 57a:21–22.
MODELING: Treat the tanna's wine exception as allowing either evaluation. Rabbi Yohanan's instruction restricts that open class for a scholar. This is textual interpretation only. -/

def initial (wine : Prop) (favorable : Prop) := ¬wine → favorable

def revision (p : Person) (wine : Prop) (scholar : Prop) (favorable : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬wine ∨ scholar → favorable)

theorem changedCases (wine : Prop) (scholar : Prop) (favorable : Prop) : initial wine favorable ∧ ¬revision «rabbi-yochanan-b-napacha» wine scholar favorable ↔ wine ∧ scholar ∧ ¬favorable := by
  unfold initial revision at *
  grind

theorem remainingAmbiguity (wine : Prop) (scholar : Prop) : revision «rabbi-yochanan-b-napacha» wine scholar True ∧ revision «rabbi-yochanan-b-napacha» wine scholar False ↔ wine ∧ ¬scholar := by
  unfold revision at *
  grind

end Talmud.WineAndScholar
