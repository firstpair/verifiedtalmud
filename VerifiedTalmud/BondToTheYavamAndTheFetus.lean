import VerifiedTalmud.Catalog
/-! 67b:13–14. One born enables eating, one not born does not, so an Israelite’s daughter does not eat through a fetus. The flags mark a priest’s daughter and a bond to an Israelite. “And returns to her father’s house” excludes one awaiting levirate marriage, so a bond to an Israelite disqualifies her. -/
namespace Talmud.BondToTheYavamAndTheFetus
open Catalog

def paragraph13 : List String := ["גמ׳", "העובר:", "אי", "בת", "כהן", "לישראל", "היא", "פסיל", "לה", "(ויקרא", "כב,", "יג)", "כנעוריה", "פרט", "למעוברת", "אי", "בת", "ישראל", "לכהן", "היא", "לא", "מאכיל", "לה", "ילוד", "מאכיל", "שאינו", "ילוד", "אינו", "מאכיל:"]
def paragraph14 : List String := ["היבם:", "אי", "בת", "כהן", "לישראל", "היא", "פסיל", "לה", "(ויקרא", "כב,", "יג)", "ושבה", "אל", "בית", "אביה", "פרט", "לשומרת", "יבם", "אי", "בת", "ישראל", "לכהן", "היא", "לא", "מאכיל", "לה", "(ויקרא", "כב,", "יא)", "קנין", "כספו", "אמר", "רחמנא", "והא", "קנין", "דאחיו", "הוא:"]

def words : List String := paragraph13 ++ paragraph14
abbrev eats (priestsDaughter israeliteBond : Bool) : Bool := priestsDaughter && !israeliteBond

theorem textualCase (b : Bool) :
    ((words.drop 23).take 6 = ["ילוד", "מאכיל", "שאינו", "ילוד", "אינו", "מאכיל:"]) ∧
    (eats false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    ((words.drop 44).take 3 = ["פרט", "לשומרת", "יבם"]) ∧
    (eats p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BondToTheYavamAndTheFetus
