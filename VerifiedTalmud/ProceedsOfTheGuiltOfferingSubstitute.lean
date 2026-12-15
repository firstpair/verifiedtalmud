import VerifiedTalmud.Catalog
/-! 19a:1. Follow the Hebrew Rabbi Eliezer as in Temurah 18b:20 and 19a:2. The aligned English reads Rabbi Elazar. Direct denotes offering the offspring itself. Fix absent maternal status throughout. The indirect route uses a replacement purchased with the proceeds. -/
namespace Talmud.ProceedsOfTheGuiltOfferingSubstitute
open Catalog

def words : List String := ["אבל", "גבי", "תמורת", "ולד", "אשם", "דליכא", "שם", "עולה", "על", "אמו", "מודי", "רבי", "אליעזר", "דבדמיו", "אין", "הוא", "עצמו", "לא", "קרב"]

abbrev route (direct maternalStatus : Bool) := if direct then maternalStatus else !maternalStatus

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 5 = ["דליכא", "שם", "עולה", "על", "אמו"] ∧
     (words.drop 10).take 9 = ["מודי", "רבי", "אליעזר", "דבדמיו", "אין", "הוא", "עצמו", "לא", "קרב"]) ∧
    (route false false = true ∧ route true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 6 = ["דבדמיו", "אין", "הוא", "עצמו", "לא", "קרב"]) ∧
    (route d false = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ProceedsOfTheGuiltOfferingSubstitute
