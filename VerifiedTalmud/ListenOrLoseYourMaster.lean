import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8a:1. Rav sent Rav Kahana to judge the man. If the man does not listen, the judge will disregard the man’s reliance on Rav. -/
namespace Talmud.ListenOrLoseYourMaster
open Catalog

def words : List String := ["פסילנא", "לך", "לדינא", "אמר", "ליה", "רב", "לרב", "כהנא", "פוק", "דייניה", "חזייה", "דהוה", "קא", "גאיס", "[ביה]", "א\"ל", "אי", "צייתא", "צייתא", "ואי", "לא", "מפיקנא", "לך", "רב", "מאונך"]

abbrev outcome (listens : Bool) := listens

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "ליה", "רב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 6).take 2 = ["לרב", "כהנא"]) else
  false

theorem textualCase (l : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav» = true ∧
     (words.drop 16).take 3 = ["אי", "צייתא", "צייתא"]) ∧
    (outcome l = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav» = true ∧
     (words.drop 19).take 6 = ["ואי", "לא", "מפיקנא", "לך", "רב", "מאונך"]) ∧
    (outcome a ≠ outcome b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ListenOrLoseYourMaster
