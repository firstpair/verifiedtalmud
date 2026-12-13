import VerifiedTalmud.Catalog
/-! 84b:14–16. Hold the size requirement fixed and compare ever being fit with being fit at eating time. Only earlier fitness followed by loss of fitness with enough food remaining distinguishes the two. Under a combined current-fitness and minimum-quantity test, crossing the quantity threshold changes the answer only for a currently fit item. -/
namespace Talmud.RabbiAndTheTwoTimesOfFitness
open Catalog

def paragraph14 : List String := ["תניא", "כארבעה", "מינייהו", "דתניא", "ר'", "אומר", "(שמות", "יב,", "מו)", "בבית", "אחד", "יאכל", "(שמות", "יב,", "מו)", "ועצם", "לא", "תשברו", "בו", "על", "הכשר", "הוא", "חייב", "ואינו", "חייב", "על", "הפסול"]
def paragraph15 : List String := ["היתה", "לו", "שעת", "הכושר", "ונפסל", "בשעת", "אכילה", "אין", "בו", "משום", "שבירת", "עצם"]
def paragraph16 : List String := ["יש", "בו", "שיעור", "אכילה", "יש", "בו", "משום", "שבירת", "עצם", "אין", "בו", "שיעור", "אכילה", "אין", "בו", "משום", "שבירת", "עצם"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
def earlierTest (earlier current size : Bool) := (earlier || current) && size
def nowTest (current size : Bool) := current && size

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 2 = ["ר'", "אומר"]) else
  false

theorem textualCase (e c s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 19).take 4 = ["על", "הכשר", "הוא", "חייב"] ∧
     (words.drop 27).take 7 = ["היתה", "לו", "שעת", "הכושר", "ונפסל", "בשעת", "אכילה"] ∧
     (words.drop 34).take 5 = ["אין", "בו", "משום", "שבירת", "עצם"]) ∧
    (earlierTest e c s ≠ nowTest c s ↔ e = true ∧ c = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 39).take 4 = ["יש", "בו", "שיעור", "אכילה"] ∧
     (words.drop 48).take 4 = ["אין", "בו", "שיעור", "אכילה"] ∧
     (words.drop 23).take 4 = ["ואינו", "חייב", "על", "הפסול"]) ∧
    (nowTest c true ≠ nowTest c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RabbiAndTheTwoTimesOfFitness
