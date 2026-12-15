import VerifiedTalmud.Catalog
/-! 60a:16–17. The first flag marks the reading that the whole Torah is called a scroll, the second the allusion to Rabbi Levi’s eight sections. The verse is accounted for without implying that the Torah was given scroll by scroll once the whole Torah is called a scroll. The flags are as before. Alternatively the verse alludes to the eight sections Rabbi Levi says were said on the day the Tabernacle was erected, which also accounts for it. -/
namespace Talmud.WholeTorahCalledAScroll
open Catalog

def paragraph16 : List String := ["ואידך", "נמי", "הכתיב", "במגילת", "ספר", "כתוב", "עלי", "ההוא", "דכל", "התורה", "כולה", "איקרי", "מגילה", "דכתיב", "(זכריה", "ה,", "ב)", "ויאמר", "אלי", "מה", "אתה", "רואה", "ואומר", "אני", "רואה", "מגילה", "עפה"]
def paragraph17 : List String := ["אי", "נמי", "לכדרבי", "לוי", "דאמר", "רבי", "לוי", "שמנה", "פרשיות", "נאמרו", "ביום", "שהוקם", "בו", "המשכן", "אלו", "הן", "פרשת", "כהנים", "ופרשת", "לוים", "ופרשת", "טמאים", "ופרשת", "שילוח", "טמאים", "ופרשת", "אחרי", "מות"]

def words : List String := paragraph16 ++ paragraph17
abbrev explained (calledScroll eightSections : Bool) : Bool := calledScroll || eightSections

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 32).take 2 = ["רבי", "לוי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 8).take 5 = ["דכל", "התורה", "כולה", "איקרי", "מגילה"]) ∧
    (explained true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 34).take 7 = ["שמנה", "פרשיות", "נאמרו", "ביום", "שהוקם", "בו", "המשכן"]) ∧
    (explained c true = true ∧ explained false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WholeTorahCalledAScroll
