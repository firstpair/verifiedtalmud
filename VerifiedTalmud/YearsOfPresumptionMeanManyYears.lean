import VerifiedTalmud.Catalog
/-! 30b:7–8. Years are counted. If the possessor held for only three years, a deed of four years ago would come first. People call many years the years of presumption; if he held more than four years, he wins. -/
namespace Talmud.YearsOfPresumptionMeanManyYears
open Catalog

def paragraph7 : List String := ["ההוא", "דאמר", "ליה", "לחבריה", "מאי", "בעית", "בהאי", "ארעא", "אמר", "ליה", "מפלניא", "זבינא", "ואכלתיה", "שני", "חזקה", "אמר", "ליה", "והא", "נקיטנא", "שטרא", "דזבני", "ליה", "מיניה", "הא", "ארבעי", "שני"]
def paragraph8 : List String := ["א\"ל", "מי", "סברת", "שני", "חזקה", "תלת", "שני", "קא", "אמינא", "שני", "חזקה", "טובא", "קא", "אמינא", "אמר", "רבא", "עבידי", "אינשי", "דקרו", "לשני", "טובא", "שני", "חזקה"]

def words : List String := paragraph7 ++ paragraph8
abbrev possessorWins (yearsHeld rivalDeedAge : Nat) : Bool := decide (3 ≤ yearsHeld) && decide (rivalDeedAge < yearsHeld)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 41).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 18).take 8 = ["נקיטנא", "שטרא", "דזבני", "ליה", "מיניה", "הא", "ארבעי", "שני"]) ∧
    (possessorWins 3 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 42).take 7 = ["עבידי", "אינשי", "דקרו", "לשני", "טובא", "שני", "חזקה"]) ∧
    (possessorWins 7 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YearsOfPresumptionMeanManyYears
