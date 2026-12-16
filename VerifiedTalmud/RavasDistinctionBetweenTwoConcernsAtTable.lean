import VerifiedTalmud.Catalog
/-! 69b:12. The entries record the separate concern about conduct and permission of the wine. The ruling allows the wine despite the first concern. The continuation on 70a distinguishes the concern about libation. Hold that concern fixed while varying the separate concession. -/
namespace Talmud.RavasDistinctionBetweenTwoConcernsAtTable
open Catalog

def words : List String := ["אמר", "רבא", "זונה", "עובדת", "כוכבים", "וישראל", "מסובין", "אצלה", "חמרא", "שרי", "נהי", "דתקיף", "להו", "יצרא", "דעבירה"]

abbrev concerns124 (otherRisk wineRisk : Bool) := (otherRisk,!wineRisk)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"] ∧
     (words.drop 5).take 5 = ["וישראל", "מסובין", "אצלה", "חמרא", "שרי"]) ∧
    (concerns124 true false = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["נהי", "דתקיף", "להו", "יצרא", "דעבירה"]) ∧
    ((concerns124 true w).2 = (concerns124 false w).2) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RavasDistinctionBetweenTwoConcernsAtTable
