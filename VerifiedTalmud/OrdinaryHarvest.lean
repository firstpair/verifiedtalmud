import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryHarvest
open Catalog

/- SOURCE: Chullin 137a:13–15.
MODELING: Represent Rabbi Yose's ordinary mode qualification under the proposed extension to customary uprooting or plucking. Causal connection to harvest is assumed. -/

def cutOnly (cut : Prop) := cut

def ordinary (p : Person) (cut : Prop) (uproot : Prop) (pluck : Prop) (customary : Prop) := p=«rabbi-yose-b-chalafta» ∧ (cut ∨ customary ∧ (uproot ∨ pluck))

def attribution14 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "מודה", "ר'", "יוסי", "במידי", "דאורחיה", "דתניא", "ר'", "יוסי", "אומר", "קציר", "אין", "לי", "אלא", "קציר", "עוקר", "מנין"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution14.drop 5).take 3 = ["לרב", "אשי", "מודה"]) else
  false

theorem additionalMethods (cut : Prop) (uproot : Prop) (pluck : Prop) (customary : Prop) : (participant «rav-ashi» = true) ∧
    (ordinary «rabbi-yose-b-chalafta» cut uproot pluck customary ∧ ¬cutOnly cut ↔ customary ∧ (uproot ∨ pluck) ∧ ¬cut) := by
  refine ⟨by decide, ?_⟩
  unfold cutOnly ordinary at *
  grind

theorem noncustomaryAlternative (cut : Prop) (uproot : Prop) (pluck : Prop) (customary : Prop) : (participant «rav-ashi» = true) ∧
    (¬customary → uproot → pluck → (ordinary «rabbi-yose-b-chalafta» cut uproot pluck customary ↔ cutOnly cut)) := by
  refine ⟨by decide, ?_⟩
  unfold cutOnly ordinary at *
  grind

end Talmud.OrdinaryHarvest
