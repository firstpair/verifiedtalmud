import VerifiedTalmud.Catalog
/-! 3a:4–7. Both dates are in year two. Crossing a boundary between the two dates would advance the year number by one. Accept the inference from the missing second-year designation in the third month. Exclude only Iyyar and Sivan here. -/
namespace Talmud.IyyarAndSivanAsYearBoundaries
open Catalog

def paragraph4 : List String := ["ואימא", "ר\"ה", "אייר"]
def paragraph5 : List String := ["לא", "סלקא", "דעתך", "דכתיב", "(שמות", "מ,", "יז)", "ויהי", "בחדש", "הראשון", "בשנה", "השנית", "באחד", "לחדש", "הוקם", "המשכן", "וכתיב", "(במדבר", "י,", "יא)", "ויהי", "בשנה", "השנית", "בחדש", "השני", "נעלה", "הענן", "מעל", "משכן", "העדות", "מדקאי", "בניסן", "וקרי", "לה", "שנה", "שנית", "וקאי", "באייר", "וקרי", "לה", "שנה", "שני'", "מכלל", "דר\"ה", "לאו", "אייר", "הוא"]
def paragraph6 : List String := ["ואימא", "ר\"ה", "סיון", "לא", "ס\"ד", "דכתיב", "(שמות", "יט,", "א)", "בחדש", "השלישי", "לצאת", "בני", "ישראל", "מארץ", "מצרים", "ואם", "איתא", "בחדש", "השלישי", "בשנה", "השנית", "לצאת", "וגו'", "מיבעי", "ליה"]
def paragraph7 : List String := ["ואימא", "תמוז", "ואימא", "אב", "ואימא", "אדר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
inductive Candidate where | iyyar | sivan | tammuz | av | adar deriving DecidableEq
abbrev fits (m : Candidate) := m ≠ .iyyar ∧ m ≠ .sivan

theorem textualCase  :
    ((words.drop 0).take 3 = ["ואימא", "ר\"ה", "אייר"] ∧
     (words.drop 33).take 6 = ["מדקאי", "בניסן", "וקרי", "לה", "שנה", "שנית"]) ∧
    (¬ ∃ n : Nat, n = 2 ∧ n + 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Candidate) :
    ((words.drop 50).take 3 = ["ואימא", "ר\"ה", "סיון"] ∧
     (words.drop 76).take 6 = ["ואימא", "תמוז", "ואימא", "אב", "ואימא", "אדר"]) ∧
    (fits m ↔ m = .tammuz ∨ m = .av ∨ m = .adar) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.IyyarAndSivanAsYearBoundaries
