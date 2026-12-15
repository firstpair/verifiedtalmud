import VerifiedTalmud.Catalog
/-! 6a:9–13. Compare actual sprinkling with a case where neither sprinkling nor an opportunity to sprinkle has occurred. Test the proposed opportunity criterion against the actual-act criterion. The challenge about sunset remains an objection to the former. -/
namespace Talmud.ShimonOnOpportunityBeforeSprinkling
open Catalog

def paragraph9 : List String := ["תא", "שמע", "ר\"ש", "אומר", "יש", "פיגול", "שמועלין", "בו", "ויש", "פיגול", "שאין", "מועלין", "בו"]
def paragraph10 : List String := ["כיצד", "לפני", "זריקה", "מועלין", "לאחר", "זריקה", "אין", "מועלין"]
def paragraph11 : List String := ["קתני", "מיהת", "לפני", "זריקה", "מועלין", "בו", "לאו", "דהוה", "שהות", "למיזרקיה", "דאי", "בעי", "זריק", "וקתני", "מועלין", "בו", "וש\"מ", "היתר", "אכילה", "שנינו"]
def paragraph12 : List String := ["לא", "דלא", "הוה", "שהות", "למיזרקיה", "אבל", "הוה", "שהות", "למיזרקיה", "[מאי]", "ה\"נ", "דנפק", "מידי", "מעילה"]
def paragraph13 : List String := ["מאי", "איריא", "דתני", "לאחר", "זריקה", "ליתני", "קודם", "שקיעה", "ולאחר", "שקיעת", "החמה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev misuse (sprinkled timeEnough opportunityCounts : Bool) := !(sprinkled || (timeEnough && opportunityCounts))

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 11 = ["ר\"ש", "אומר", "יש", "פיגול", "שמועלין", "בו", "ויש", "פיגול", "שאין", "מועלין", "בו"] ∧
     (words.drop 14).take 7 = ["לפני", "זריקה", "מועלין", "לאחר", "זריקה", "אין", "מועלין"]) ∧
    (misuse false false p = true ∧ misuse true t p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 4 = ["דלא", "הוה", "שהות", "למיזרקיה"] ∧
     (words.drop 60).take 6 = ["ליתני", "קודם", "שקיעה", "ולאחר", "שקיעת", "החמה"]) ∧
    ((misuse false t true ≠ misuse false t false) ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ShimonOnOpportunityBeforeSprinkling
