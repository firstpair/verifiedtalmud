import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:6–7. The first flag marks the common feature, the second a refutation by a fixed value. Both are offerings of the most sacred order whose blood brought inside is valid; so the guilt offering would be valid too. The guilt offering has a fixed value and the others do not, so the derivation fails. -/
namespace Talmud.GuiltOfferingHasAFixedValue
open Catalog

def paragraph6 : List String := ["עולה", "תוכיח", "וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שהן", "קדשי", "קדשים", "ונכנס", "(דמן)", "לפנים", "כשרין", "אף", "אני", "אביא", "אשם", "שהוא", "קודש", "קדשים", "ונכנס", "דמו", "לפנים", "כשר"]
def paragraph7 : List String := ["אמר", "ליה", "רבא", "מברניש", "לרב", "אשי", "ולפרוך", "מה", "להצד", "השוה", "שבהן", "שכן", "אין", "להן", "קצבה", "תאמר", "באשם", "שיש", "לו", "קצבה"]

def words : List String := paragraph6 ++ paragraph7
abbrev derivationStands (commonFeature refutedByFixedValue : Bool) := commonFeature && !refutedByFixedValue

def inPassage (p : Person) : Bool :=
  if p = «rava-of-barnish» then decide ((words.drop 37).take 2 = ["רבא", "מברניש"]) else
  if p = «rav-ashi» then decide ((words.drop 39).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rava-of-barnish» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 6 = ["הצד", "השוה", "שבהן", "שהן", "קדשי", "קדשים"]) ∧
    (derivationStands true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava-of-barnish» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 46).take 9 = ["שכן", "אין", "להן", "קצבה", "תאמר", "באשם", "שיש", "לו", "קצבה"]) ∧
    (derivationStands true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuiltOfferingHasAFixedValue
