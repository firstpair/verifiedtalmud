import VerifiedTalmud.Catalog
/-! 9b:9–10. Dead Sea. Dies. -/
namespace Talmud.SinOfferingAtonedDies
open Catalog

def paragraph9 : List String := ["הא", "גופה", "קשיא", "עד", "שלא", "קרבה", "חטאתו", "יוסיף", "ויביא", "חטאתו", "משקרבה", "חטאתו", "ילכו", "לים", "המלח", "וקתני", "כל", "קרבנות", "המזבח", "למזבח", "ול\"ש", "דאיכפור", "בעלים", "ול\"ש", "היכא", "דלא", "איכפור"]
def paragraph10 : List String := ["רישא", "ר'", "שמעון", "היא", "דאמר", "כל", "חטאת", "שכיפרו", "בעליה", "תמות"]

def words : List String := paragraph9 ++ paragraph10
abbrev dies5617 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 28).take 2 = ["ר'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 5 = ["משקרבה", "חטאתו", "ילכו", "לים", "המלח"]) ∧
    (dies5617 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 5 = ["כל", "חטאת", "שכיפרו", "בעליה", "תמות"]) ∧
    (dies5617 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinOfferingAtonedDies
