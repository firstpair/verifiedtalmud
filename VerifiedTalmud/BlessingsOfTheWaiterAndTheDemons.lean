import VerifiedTalmud.Catalog
/-! 6a:1–2. The first flag says he waited for his fellow to finish praying, the second that he left before him. One who waits merits the blessings; one who leaves early does not. The flag says the eye is given leave to see; the number counts the creatures who withstand the demons. If the eye could see, none could withstand them. -/
namespace Talmud.BlessingsOfTheWaiterAndTheDemons
open Catalog

def paragraph1 : List String := ["אמר", "ר'", "יוסי", "ברבי", "חנינא", "זוכה", "לברכות", "הללו", "שנאמר", "(ישעיהו", "מח,", "יח)", "לוא", "הקשבת", "למצותי", "ויהי", "כנהר", "שלומך", "וצדקתך", "כגלי", "הים", "ויהי", "כחול", "זרעך", "וצאצאי", "מעיך", "וגו':"]
def paragraph2 : List String := ["תניא", "אבא", "בנימין", "אומר", "אלמלי", "נתנה", "רשות", "לעין", "לראות", "אין", "כל", "בריה", "יכולה", "לעמוד", "מפני", "המזיקין"]

def words : List String := paragraph1 ++ paragraph2
abbrev blessed (waited leftEarly : Bool) : Bool := waited && !leftEarly
abbrev withstand (eyeSees : Bool) (creatures : Nat) : Nat := if eyeSees then 0 else creatures

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 2).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «abba-binyamin» then decide ((words.drop 28).take 2 = ["אבא", "בנימין"]) else
  false

theorem textualCase (w l : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abba-binyamin» = true ∧
     (words.drop 5).take 3 = ["זוכה", "לברכות", "הללו"]) ∧
    (blessed w l = true ↔ w = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abba-binyamin» = true ∧
     (words.drop 31).take 12 = ["אלמלי", "נתנה", "רשות", "לעין", "לראות", "אין", "כל", "בריה", "יכולה", "לעמוד", "מפני", "המזיקין"]) ∧
    (withstand true n = 0 ∧ withstand false n = n) := by
  refine ⟨by decide, ?_⟩
  simp [withstand]

end Talmud.BlessingsOfTheWaiterAndTheDemons
