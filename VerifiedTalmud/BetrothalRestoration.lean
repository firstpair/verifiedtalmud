import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BetrothalRestoration
open Catalog
set_option autoImplicit false

def permitted (p : Person) (s t n : Prop) := p=«shimon-bar-yochai» ∧ (¬n ∧ (s ∨ t))

def attribution13 : List String := ["מתני׳", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "מן", "האירוסין", "לא", "יאכלו", "בתרומה", "רבי", "אלעזר", "ורבי", "שמעון", "מכשירין"]
def attribution15 : List String := ["גמ׳", "תניא", "אמר", "ר\"מ", "ק\"ו", "ומה", "קדושי", "רשות", "אין", "מאכילין", "קדושי", "עבירה", "לא", "כ\"ש"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((attribution13.drop 13).take 4 = ["רבי", "אלעזר", "ורבי", "שמעון"]) else
  if p = «rabbi-meir» then decide ((attribution15.drop 2).take 3 = ["אמר", "ר\"מ", "ק\"ו"]) else
  false

theorem gap (t n : Prop) : (participant «rabbi-elazar-b-shamua» = true ∧
     participant «rabbi-meir» = true) ∧
    ((permitted «shimon-bar-yochai» True t n ∧ ¬permitted «shimon-bar-yochai» False t n) ↔ ¬n ∧ ¬t) := by
  refine ⟨by decide, ?_⟩
  unfold permitted at *
  grind

theorem release (s n : Prop) : (participant «rabbi-elazar-b-shamua» = true ∧
     participant «rabbi-meir» = true) ∧
    ((permitted «shimon-bar-yochai» s True n ∧ ¬permitted «shimon-bar-yochai» s False n) ↔ ¬s ∧ ¬n) := by
  refine ⟨by decide, ?_⟩
  unfold permitted at *
  grind

end Talmud.BetrothalRestoration
