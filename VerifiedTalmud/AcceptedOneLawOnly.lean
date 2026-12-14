import VerifiedTalmud.Catalog
/-! 22a:12–13. The flag records his acceptance of that law for the matter at hand. The reply separates the law he accepted from the law of interest, which he did not accept. -/
namespace Talmud.AcceptedOneLawOnly
open Catalog

def paragraph12 : List String := ["מ\"מ", "לרב", "אסי", "קשיא", "לעולם", "בבעל", "חוב", "עובד", "כוכבים", "שקיבל", "עליו", "לדון", "בדיני", "ישראל"]
def paragraph13 : List String := ["אי", "הכי", "רבית", "נמי", "לא", "לישקול", "שקיבל", "עליו", "לזו", "ולא", "קיבל", "עליו", "לזו"]

def words : List String := paragraph12 ++ paragraph13
abbrev judged (accepted : Bool) := accepted
abbrev takesInterest (acceptedInterestLaw : Bool) := !acceptedInterestLaw

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 1).take 2 = ["לרב", "אסי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 4).take 10 = ["לעולם", "בבעל", "חוב", "עובד", "כוכבים", "שקיבל", "עליו", "לדון", "בדיני", "ישראל"]) ∧
    (judged a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 16).take 4 = ["רבית", "נמי", "לא", "לישקול"] ∧
     (words.drop 20).take 7 = ["שקיבל", "עליו", "לזו", "ולא", "קיבל", "עליו", "לזו"]) ∧
    (takesInterest a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AcceptedOneLawOnly
