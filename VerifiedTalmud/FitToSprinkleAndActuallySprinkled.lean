import VerifiedTalmud.Catalog
import VerifiedTalmud.CrossingTheMisuseBoundary
/-! 6a:14, 6a:15–17, 6a:18–19. Take a regular rite that can only be done after readiness. The contrast between the opportunity for sprinkling and actual permission to eat occurs in the interval before performance. Use the alternative restricting this clause to before sprinkling. Both hypotheses predict liability then. Extending the report to after sprinkling is the only way to distinguish them here. Under the proposed answer even an irregular rite removes existing liability, but imposing liability requires a proper rite. Compare application to the two initial states under the same conditions. -/
namespace Talmud.FitToSprinkleAndActuallySprinkled
open Catalog

def paragraph14 : List String := ["ה\"נ", "קאמר", "קודם", "שיראה", "לזריקה", "לאחר", "שיראה", "לזריקה"]
def paragraph15 : List String := ["ת\"ש", "הפיגול", "בקדשי", "קדשים", "מועלין", "מאי", "לאו", "דזרק", "ושמע", "מינה", "היתר", "אכילה", "שנינו", "לא", "דלא", "זרק"]
def paragraph16 : List String := ["אבל", "זרק", "מאי", "הכי", "נמי", "דאין", "מועלין", "בו", "מאי", "איריא", "דתני", "בקדשים", "קלים", "אין", "מועלין", "בו"]
def paragraph17 : List String := ["ליתני", "כאן", "לפני", "זריקה", "כאן", "לאחר", "זריקה"]
def paragraph18 : List String := ["הא", "אתיא", "לאשמועינן", "כל", "לאיתויי", "לידי", "מעילה", "זריקה", "כתיקנה", "מייתי", "לידי", "מעילה"]
def paragraph19 : List String := ["כל", "לאפוקי", "מידי", "מעילה", "אפילו", "שלא", "כתיקנה", "נמי", "מפקע", "מידי", "מעילה:"]
def context6ap9 : List String := ["תא", "שמע", "ר\"ש", "אומר", "יש", "פיגול", "שמועלין", "בו", "ויש", "פיגול", "שאין", "מועלין", "בו"]
def context6ap10 : List String := ["כיצד", "לפני", "זריקה", "מועלין", "לאחר", "זריקה", "אין", "מועלין"]
def context6ap12 : List String := ["לא", "דלא", "הוה", "שהות", "למיזרקיה", "אבל", "הוה", "שהות", "למיזרקיה", "[מאי]", "ה\"נ", "דנפק", "מידי", "מעילה"]
def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19

open CrossingTheMisuseBoundary
def byReadiness (ready : Bool) := !ready
def byEating (done regular : Bool) := !(done && regular)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context6ap9.drop 0).take 4 = ["תא", "שמע", "ר\"ש", "אומר"]) else
  false

theorem possibleEarlier (r d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context6ap10.drop 1).take 7 = ["לפני", "זריקה", "מועלין", "לאחר", "זריקה", "אין", "מועלין"] ∧
     (context6ap12.drop 0).take 5 = ["לא", "דלא", "הוה", "שהות", "למיזרקיה"] ∧
     (words.drop 2).take 6 = ["קודם", "שיראה", "לזריקה", "לאחר", "שיראה", "לזריקה"]) ∧
    ((d = true → r = true) → (byReadiness r ≠ byEating d true ↔ r = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem qualification (s : Bool) :
    ((words.drop 9).take 4 = ["הפיגול", "בקדשי", "קדשים", "מועלין"] ∧
     (words.drop 27).take 5 = ["הכי", "נמי", "דאין", "מועלין", "בו"] ∧
     (words.drop 40).take 7 = ["ליתני", "כאן", "לפני", "זריקה", "כאן", "לאחר", "זריקה"]) ∧
    (status true s true false ≠ status true s false false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem asymmetric (s r : Bool) :
    ((words.drop 50).take 9 = ["כל", "לאיתויי", "לידי", "מעילה", "זריקה", "כתיקנה", "מייתי", "לידי", "מעילה"] ∧
     (words.drop 63).take 7 = ["אפילו", "שלא", "כתיקנה", "נמי", "מפקע", "מידי", "מעילה:"]) ∧
    ((status true s true r = false ∧ status false s true r = false) ↔ s = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.FitToSprinkleAndActuallySprinkled
