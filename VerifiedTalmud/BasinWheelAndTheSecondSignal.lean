import VerifiedTalmud.Catalog
/-! 21b:9–11. Order the two people by the description of their roles. Use the alternative account in which hearing either cue brings a priest. -/
namespace Talmud.BasinWheelAndTheSecondSignal
open Catalog

def paragraph9 : List String := ["מיתיבי", "לא", "היו", "רואין", "אותו", "ולא", "שומעין", "את", "קולו", "עד", "ששומעים", "קול", "של", "עץ", "שעשה", "בן", "קטין", "מוכני", "לכיור", "והן", "אומרים", "הגיע", "[עת]", "קידוש", "ידים", "ורגלים", "מן", "הכיור", "מאי", "לאו", "דמסלק", "ליה", "אלמא", "משקע", "ליה"]
def paragraph10 : List String := ["לא", "דמשקע", "ליה", "אי", "דמשקע", "ליה", "מי", "משתמע", "קליה", "משקע", "ליה", "בגילגלא"]
def paragraph11 : List String := ["לישנא", "אחרינא", "דמשקע", "ליה", "בחומרתיה", "כי", "כי", "היכי", "דלישתמע", "קליה", "ולשמעי", "וליתי", "והא", "הוה", "גביני", "כרוז", "בי", "תרי", "היכרי", "הוו", "עבדי", "דשמע", "מהאי", "אתי", "ושמע", "מהאי", "אתי:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev called (wheel herald : Bool) := wheel || herald
abbrev signals := [«ben-qatin», «gevini-the-crier»]

def inPassage (p : Person) : Bool :=
  if p = «ben-qatin» then decide ((words.drop 15).take 2 = ["בן", "קטין"]) else
  if p = «gevini-the-crier» then decide ((words.drop 61).take 1 = ["גביני"]) else
  false

theorem textualCase  :
    (inPassage «ben-qatin» = true ∧
     inPassage «gevini-the-crier» = true ∧
     (words.drop 14).take 5 = ["שעשה", "בן", "קטין", "מוכני", "לכיור"] ∧
     (words.drop 59).take 4 = ["והא", "הוה", "גביני", "כרוז"]) ∧
    (signals.head? = some «ben-qatin» ∧ signals.getLast? = some «gevini-the-crier» ∧ «gevini-the-crier» ≠ «ben-qatin») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w h : Bool) :
    (inPassage «ben-qatin» = true ∧
     inPassage «gevini-the-crier» = true ∧
     (words.drop 63).take 11 = ["בי", "תרי", "היכרי", "הוו", "עבדי", "דשמע", "מהאי", "אתי", "ושמע", "מהאי", "אתי:"]) ∧
    (called w h ≠ h ↔ w = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> decide

end Talmud.BasinWheelAndTheSecondSignal
