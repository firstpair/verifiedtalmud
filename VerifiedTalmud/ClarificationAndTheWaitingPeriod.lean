import VerifiedTalmud.Catalog
/-! 41b:11–16. Stipulate that Elijah identifies the betrothed sister. This resolves a factual doubt. Even certainty about absence of pregnancy leaves the uniform waiting rule, as the example of a minor shows. Use elapsed whole months and the baraita’s sequence. First use the deceased husband’s estate. After that interval only the stated flight after a court order activates the surviving brother’s duty in this table. -/
namespace Talmud.ClarificationAndTheWaitingPeriod
open Catalog

def paragraph11 : List String := ["מאי", "ספקות", "אילימא", "ספק", "קדושין", "אמאי", "לא", "מתיבמות", "תתייבם", "ואין", "בכך", "כלום"]
def paragraph12 : List String := ["אלא", "לאו", "ספק", "שקידש", "אחת", "משתי", "אחיות", "ואינו", "יודע", "איזו", "מהן", "קידש", "וקתני", "חולצת"]
def paragraph13 : List String := ["הכי", "השתא", "התם", "אם", "יבא", "אליהו", "ויאמר", "דהא", "קידש", "בת", "חליצה", "וייבום", "היא"]
def paragraph14 : List String := ["הכא", "אם", "יבא", "אליהו", "ויאמר", "דהא", "לא", "איעברה", "מי", "משגח", "ביה", "ויבמינן", "לה", "הא", "קטנה", "דלאו", "בת", "איעבורי", "היא", "ואפ\"ה", "צריכה", "להמתין", "ג'", "חדשים"]
def paragraph15 : List String := ["ת\"ר", "יבמה", "שלשה", "חדשים", "הראשונים", "נזונת", "משל", "בעל", "מכאן", "ואילך", "אינה", "נזונת", "לא", "משל", "בעל", "ולא", "משל", "יבם"]
def paragraph16 : List String := ["עמד", "בדין", "וברח", "נזונת", "משל", "יבם"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context41bp13 : List String := ["הכי", "השתא", "התם", "אם", "יבא", "אליהו", "ויאמר", "דהא", "קידש", "בת", "חליצה", "וייבום", "היא"]
def mayProceed (identified waiting : Bool) := identified && !waiting
def support (months : Nat) (fledAfterOrder : Bool) :=
  (decide (months < 3), decide (3 ≤ months) && fledAfterOrder)
def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((context41bp13.drop 5).take 1 = ["אליהו"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 3).take 2 = ["ספק", "קדושין"] ∧
     (words.drop 15).take 4 = ["שקידש", "אחת", "משתי", "אחיות"] ∧
     (words.drop 33).take 2 = ["דהא", "קידש"] ∧
     (words.drop 58).take 3 = ["ואפ\"ה", "צריכה", "להמתין"]) ∧
    (mayProceed true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Nat) (f : Bool) :
    ((words.drop 64).take 4 = ["יבמה", "שלשה", "חדשים", "הראשונים"] ∧
     (words.drop 81).take 6 = ["עמד", "בדין", "וברח", "נזונת", "משל", "יבם"]) ∧
    ((support m f).1 = false ∧ (support m f).2 = false ↔ 3 ≤ m ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> simp [support] <;> omega

end Talmud.ClarificationAndTheWaitingPeriod
