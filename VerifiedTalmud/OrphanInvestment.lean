import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OrphanInvestment
open Catalog

/- SOURCE: Bava Metzia 70a:5–6.
MODELING: Use the first report chain for the orphan exception without excluding the alternative. Booleans indicate nearness, with the ordinary class from the baraita. -/

def exceptional (p : Person) (profit : Prop) (loss : Prop) := p=«rav-chisda» ∧ profit ∧ ¬loss

def ordinary (profit : Prop) (loss : Prop) := profit ↔ loss

def pious (profit : Prop) (loss : Prop) := loss ∧ ¬profit

def attribution5 : List String := ["אמר", "רבה", "בר", "שילא", "אמר", "רב", "חסדא", "ואמרי", "לה", "אמר", "רבה", "בר", "יוסף", "בר", "חמא", "אמר", "רב", "ששת", "מעות", "של", "יתומים", "מותר", "להלוותן", "קרוב", "לשכר", "ורחוק", "להפסד"]

def participant (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((attribution5.drop 1).take 3 = ["רבה", "בר", "שילא"]) else
  if p = «rabba-bar-yosef-bar-hama» then decide ((attribution5.drop 10).take 5 = ["רבה", "בר", "יוסף", "בר", "חמא"]) else
  if p = «rav-sheshet» then decide ((attribution5.drop 16).take 2 = ["רב", "ששת"]) else
  false

theorem outsideOrdinaryTerms (profit : Prop) (loss : Prop) : (participant «rabba-bar-sheila» = true ∧
     participant «rabba-bar-yosef-bar-hama» = true ∧
     participant «rav-sheshet» = true) ∧
    (¬ordinary profit loss ↔ exceptional «rav-chisda» profit loss ∨ pious profit loss) := by
  refine ⟨by decide, ?_⟩
  unfold exceptional ordinary pious at *
  grind

theorem swappedExposures (profit : Prop) (loss : Prop) : (participant «rabba-bar-sheila» = true ∧
     participant «rabba-bar-yosef-bar-hama» = true ∧
     participant «rav-sheshet» = true) ∧
    (exceptional «rav-chisda» profit loss → pious loss profit ∧ ¬exceptional «rav-chisda» loss profit) := by
  refine ⟨by decide, ?_⟩
  unfold exceptional pious at *
  grind

end Talmud.OrphanInvestment
