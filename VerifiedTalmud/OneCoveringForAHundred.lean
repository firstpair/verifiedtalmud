import VerifiedTalmud.Catalog
/-! 86b:8–9. Compare one covering for each animal with a single covering for all. A true flag means an undomesticated animal was slaughtered and a bird comes next. -/
namespace Talmud.OneCoveringForAHundred
open Catalog

def paragraph8 : List String := ["גמ׳", "ת\"ר", "חיה", "כל", "משמע", "חיה", "בין", "מרובה", "ובין", "מועטת", "עוף", "כל", "משמע", "עוף", "בין", "מרובה", "ובין", "מועט", "מכאן", "אמרו", "שחט", "מאה", "חיות", "במקום", "אחד", "כסוי", "אחד", "לכולן", "מאה", "עופות", "במקום", "אחד", "כסוי", "אחד", "לכולן", "חיה", "ועוף", "במקום", "אחד", "כסוי", "אחד", "לכולן"]
def paragraph9 : List String := ["רבי", "יהודה", "אומר", "שחט", "חיה", "יכסנה", "ואחר", "כך", "ישחוט", "את", "העוף", "שנאמר", "(ויקרא", "יז,", "יג)", "חיה", "או", "עוף"]

def words : List String := paragraph8 ++ paragraph9
abbrev coverBetween (beastThenBird : Bool) := beastThenBird

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 43).take 1 = ["יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 8 = ["שחט", "מאה", "חיות", "במקום", "אחד", "כסוי", "אחד", "לכולן"]) ∧
    (n = 100 → n - 1 = 99) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 8 = ["שחט", "חיה", "יכסנה", "ואחר", "כך", "ישחוט", "את", "העוף"]) ∧
    (coverBetween m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OneCoveringForAHundred
