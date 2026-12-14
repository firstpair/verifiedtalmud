import VerifiedTalmud.Catalog
/-! 7a:11. Restrict attention to Abaye and Rava with an otherwise valid offering. Distinguish consent to sacrifice from consent to atonement. Within this model both deny atonement exactly when consent to sacrifice is absent. -/
namespace Talmud.AtonementTwoConsents
open Catalog

def words : List String := ["ובפלוגתא", "האומר", "לא", "יתכפר", "לי", "חטאתי", "אביי", "אמר", "אינה", "מכפרת", "רבא", "אמר", "מכפרת", "היכא", "דאמר", "לא", "תיקרב", "דכולי", "עלמא", "לא", "פליגי", "דלא", "מכפרת", "דכתיב", "יקריב", "אותו", "לרצונו", "כי", "פליגי", "דאמר", "תיקרב", "ולא", "תכפר", "אביי", "אמר", "אין", "מכפרת", "דהא", "אמר", "לא", "תכפר", "רבא", "אמר", "מכפרת", "כיון", "דאמר", "תיקרב", "כפרה", "ממילא", "אתי"]

abbrev atones (who : Person) (offer allow : Bool) := offer && (decide (who = «rava») || allow)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  false

theorem textualCase (offer allow : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 6 = ["כי", "פליגי", "דאמר", "תיקרב", "ולא", "תכפר"]) ∧
    (atones «abaye» offer allow ≠ atones «rava» offer allow ↔ offer = true ∧ allow = false) := by
  refine ⟨by decide, ?_⟩
  cases offer <;> cases allow <;> decide

theorem consequence (o a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 10 = ["היכא", "דאמר", "לא", "תיקרב", "דכולי", "עלמא", "לא", "פליגי", "דלא", "מכפרת"]) ∧
    ((atones «abaye» o a = false ∧ atones «rava» o a = false) ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

end Talmud.AtonementTwoConsents
