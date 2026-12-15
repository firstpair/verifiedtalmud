import VerifiedTalmud.Catalog
/-! 27a:13–14. Represent the two sukkot at Tiberias and Tzippori by distinct Boolean values. Use the aligned attribution of the reply to Rabbi Eliezer. The explicit name opens the following baraita. Test only the change of sukka. -/
namespace Talmud.TheTwoSukkotOfTheSteward
open Catalog

def paragraph13 : List String := ["ועוד", "שאלו", "כגון", "אני", "שיש", "לי", "שתי", "נשים", "אחת", "בטבריא", "ואחת", "בציפורי", "ויש", "לי", "שתי", "סוכות", "אחת", "בטבריא", "ואחת", "בציפורי", "מהו", "שאצא", "מסוכה", "לסוכה", "ואפטר", "אמר", "לו", "לא", "שאני", "אומר", "כל", "היוצא", "מסוכה", "לסוכה", "בטל", "מצותה", "של", "ראשונה"]
def paragraph14 : List String := ["תניא", "ר'", "אליעזר", "אומר"]

def words : List String := paragraph13 ++ paragraph14
abbrev leavesFirst (first second : Bool) := first != second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 39).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 4 = ["אחת", "בטבריא", "ואחת", "בציפורי"] ∧
     (words.drop 20).take 5 = ["מהו", "שאצא", "מסוכה", "לסוכה", "ואפטר"]) ∧
    (leavesFirst a b = leavesFirst b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 30).take 8 = ["כל", "היוצא", "מסוכה", "לסוכה", "בטל", "מצותה", "של", "ראשונה"] ∧
     (words.drop 38).take 4 = ["תניא", "ר'", "אליעזר", "אומר"]) ∧
    (leavesFirst a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheTwoSukkotOfTheSteward
