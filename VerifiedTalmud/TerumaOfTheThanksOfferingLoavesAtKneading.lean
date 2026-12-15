import VerifiedTalmud.Catalog
/-! 12b:6–7. He may not take one loaf for all, nor a sliver from each loaf; he must take one from each of the four kinds, leavened bread, loaves, wafers and scalded flour, so four in all. He separated them at the kneading, one piece of dough from each kind; the flags mark separation at kneading and taking one from each kind. -/
namespace Talmud.TerumaOfTheThanksOfferingLoavesAtKneading
open Catalog

def paragraph6 : List String := ["והא", "בעי", "למשקל", "תרומה", "וכי", "תימא", "דשקיל", "חדא", "ריפתא", "על", "כולה", "והתנן", "אחד", "מכל", "קרבן", "שלא", "יטול", "מקרבן", "על", "חבירו", "וכי", "תימא", "דשקיל", "פרוסה", "מכל", "חד", "וחד", "והתנן", "אחד", "שלא", "יטול", "פרוסה"]
def paragraph7 : List String := ["אלא", "דאפרשינהו", "בלישה", "דשקיל", "חדא", "מחמץ", "וחדא", "מן", "חלות", "וחדא", "מן", "רקיקים", "וחדא", "מן", "רבוכה"]

def words : List String := paragraph6 ++ paragraph7
abbrev kinds : Nat := 4
abbrev pieces (perKind : Nat) : Nat := kinds * perKind
abbrev beforeSprinkling (atKneading : Bool) : Bool := atKneading

theorem textualCase  :
    ((words.drop 11).take 4 = ["והתנן", "אחד", "מכל", "קרבן"]) ∧
    (pieces 1 = 4 ∧ pieces 1 ≠ 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    ((words.drop 33).take 2 = ["דאפרשינהו", "בלישה"]) ∧
    (beforeSprinkling true = true ∧ beforeSprinkling false = false ∧ beforeSprinkling k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TerumaOfTheThanksOfferingLoavesAtKneading
