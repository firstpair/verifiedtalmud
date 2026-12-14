import VerifiedTalmud.Catalog

namespace Talmud.ChestOrWine
open Catalog

/- SOURCE: Menachot 30b:16–17.
MODELING: Read Pappa and Nahman as competing identifications of one report. Single reference is an explicit premise, not a resolution of the dispute. -/

def pappa (p : Person) (chest : Prop) := p=«rav-pappa» ∧ chest

def nahman (p : Person) (wine : Prop) := p=«rav-nahman-b-yitzhak» ∧ wine

def single (chest : Prop) (wine : Prop) := ¬(chest ∧ wine)

theorem competingIdentifications (chest : Prop) (wine : Prop) : single chest wine → pappa «rav-pappa» chest → ¬nahman «rav-nahman-b-yitzhak» wine := by
  unfold pappa nahman single at *
  grind

theorem needForCompleteness (chest : Prop) (wine : Prop) : single chest wine → ( (¬pappa «rav-pappa» chest → nahman «rav-nahman-b-yitzhak» wine) ↔ (chest ∨ wine)) := by
  unfold pappa nahman single at *
  grind

end Talmud.ChestOrWine
