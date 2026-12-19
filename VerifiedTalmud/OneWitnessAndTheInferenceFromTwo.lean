import VerifiedTalmud.Catalog
/-! 12a:1–2. The argument from redundancy reduces the example to one witness and no contradiction. Separate that ground from the later disputed rule involving two witnesses. Use the fuller formulation repeated below. Rabbi Meir argues from the greater judicial consequence. Rabbi Yehuda treats a person as credible about himself even against many. Restrict the table to the offering obligation under dispute. -/
namespace Talmud.OneWitnessAndTheInferenceFromTwo
open Catalog

def paragraph1 : List String := ["אלא", "לאו", "בחד", "וקתני", "כי", "אין", "מכחישן", "מהימן", "שמע", "מינה:"]
def paragraph2 : List String := ["א\"ר", "מאיר", "קל", "וחומר", "כו':"]

def words : List String := paragraph1 ++ paragraph2
def context11bp21 : List String := ["במאי", "עסקינן", "אלימא", "בתרין", "תרין", "ואין", "מכחישן", "קרא", "בעי"]
def context12ap2 : List String := ["א\"ר", "מאיר", "קל", "וחומר", "כו':"]
def context12ap11 : List String := ["יכול", "אפילו", "שנים", "מכחישין", "א\"ר", "מאיר", "אם", "הביאוהו", "שנים", "לידי", "מיתה", "חמורה", "לא", "יביאוהו", "לידי", "קרבן", "הקל", "ר'", "יהודה", "אומר", "נאמן", "אדם", "על", "עצמו", "יותר", "ממאה", "איש"]
abbrev sufficient (count : Nat) (denial meir : Bool) :=
  (1 ≤ count ∧ denial = false) ∨ (2 ≤ count ∧ meir = true)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context12ap2.drop 1).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context12ap11.drop 17).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (d m : Bool) :
    ((words.drop 2).take 6 = ["בחד", "וקתני", "כי", "אין", "מכחישן", "מהימן"]) ∧
    (((context11bp21.drop 4).take 5 = ["תרין", "ואין", "מכחישן", "קרא", "בעי"]) ∧ (sufficient 1 d m ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 4 = ["א\"ר", "מאיר", "קל", "וחומר"]) ∧
    (((context12ap11.drop 6).take 11 = ["אם", "הביאוהו", "שנים", "לידי", "מיתה", "חמורה", "לא", "יביאוהו", "לידי", "קרבן", "הקל"]) ∧ ((sufficient n true true ∧ ¬ sufficient n true false) ↔ 2 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [sufficient]

end Talmud.OneWitnessAndTheInferenceFromTwo
