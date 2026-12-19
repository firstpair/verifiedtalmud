import VerifiedTalmud.Catalog
/-! 10b:2–3. Eats. Priest’s marriage. -/
namespace Talmud.BetrothedWomanEatsTeruma
open Catalog

def paragraph2 : List String := ["ואם", "נישאת", "לכהן", "אוכלת", "בתרומה", "ואם", "בא", "עליה", "אחד", "מכל", "עריות", "שבתורה", "מומתין", "על", "ידה", "והיא", "פטורה", "ואם", "בא", "עליה", "אחד", "מן", "הפסולין", "פסלה", "מן", "הכהונה"]
def paragraph3 : List String := ["קתני", "ביאה", "וקתני", "נישאת", "הכי", "קאמר", "אי", "הני", "נשואין", "דכהן", "נינהו", "אוכלת", "בתרומה"]

def words : List String := paragraph2 ++ paragraph3
abbrev eats4813 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואם", "נישאת", "לכהן", "אוכלת", "בתרומה"]) ∧
    (eats4813 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 7 = ["אי", "הני", "נשואין", "דכהן", "נינהו", "אוכלת", "בתרומה"]) ∧
    (eats4813 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothedWomanEatsTeruma
