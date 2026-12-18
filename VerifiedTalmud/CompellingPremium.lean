import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.CatalogAdditions

namespace Talmud.CompellingPremium
open Catalog

/- SOURCE: Avodah Zarah 72a:9.
MODELING: Use the higher-price objection in Jacob of Nehar Pekod’s example. The comparison quantifies the premium only and does not infer compulsion from every increase. -/

def prices (quoted : Nat) (paid : Nat) (premium : Nat) := quoted+premium=paid

def attribution9 : List String := ["ההוא", "גברא", "דאמר", "ליה", "לחבריה", "אי", "מזביננא", "לה", "להא", "ארעא", "מזביננא", "לך", "במאה", "זוזי", "אזל", "זבנה", "לאיניש", "אחרינא", "במאה", "ועשרין", "אמר", "רב", "כהנא", "קנה", "קמא", "מתקיף", "לה", "רב", "יעקב", "מנהר", "פקוד", "האי", "זוזי", "אנסוהו", "והלכתא", "כרב", "יעקב", "מנהר", "פקוד"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution9.drop 21).take 2 = ["רב", "כהנא"]) else
  if p = «rav-yaakov-of-nehar-pekod» then decide ((attribution9.drop 34).take 5 = ["והלכתא", "כרב", "יעקב", "מנהר", "פקוד"]) else
  false

theorem exactUplift (quoted : Nat) (paid : Nat) (premium : Nat) : (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-yaakov-of-nehar-pekod» = true) ∧
    (prices quoted paid premium → quoted=100 → paid=120 → 5*premium=quoted ∧ 6*premium=paid) := by
  refine ⟨by decide, ?_⟩
  unfold prices at *
  grind

theorem generalComparison (quoted : Nat) (paid : Nat) (premium : Nat) : (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-yaakov-of-nehar-pekod» = true) ∧
    (prices quoted paid premium → (5*premium≥quoted ↔ 6*premium≥paid)) := by
  refine ⟨by decide, ?_⟩
  unfold prices at *
  grind

end Talmud.CompellingPremium
