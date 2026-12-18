import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ChestOrWine
open Catalog

/- SOURCE: Menachot 30b:16–17.
MODELING: Read Pappa and Nahman as competing identifications of one report. Single reference is an explicit premise, not a resolution of the dispute. -/

def pappa (p : Person) (chest : Prop) := p=«rav-pappa» ∧ chest

def nahman (p : Person) (wine : Prop) := p=«rav-nahman-b-yitzhak» ∧ wine

def single (chest : Prop) (wine : Prop) := ¬(chest ∧ wine)

def attribution16 : List String := ["הא", "איתמר", "עלה", "אמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "רבי", "יוחנן", "הלכה", "כרבי", "שמעון", "שזורי", "ואם", "איתא", "הוא", "נמי", "לימא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((attribution16.drop 4).take 4 = ["רבי", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution16.drop 9).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-shezuri» then decide ((attribution16.drop 12).take 3 = ["כרבי", "שמעון", "שזורי"]) else
  false

theorem competingIdentifications (chest : Prop) (wine : Prop) : (participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-shezuri» = true) ∧
    (single chest wine → pappa «rav-pappa» chest → ¬nahman «rav-nahman-b-yitzhak» wine) := by
  refine ⟨by decide, ?_⟩
  unfold pappa nahman single at *
  grind

theorem needForCompleteness (chest : Prop) (wine : Prop) : (participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-shezuri» = true) ∧
    (single chest wine → ( (¬pappa «rav-pappa» chest → nahman «rav-nahman-b-yitzhak» wine) ↔ (chest ∨ wine))) := by
  refine ⟨by decide, ?_⟩
  unfold pappa nahman single at *
  grind

end Talmud.ChestOrWine
