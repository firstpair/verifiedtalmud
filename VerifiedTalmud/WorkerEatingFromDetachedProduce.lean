import VerifiedTalmud.Catalog
/-! 88b:12–13. The verse says “standing grain” twice. The number counts the mentions; one is needed for a person in attached produce and the spare one is applied to a person in detached produce. The first flag says the produce is attached, the second that the worker was hired to carry. “When you come into your neighbour’s vineyard” covers one hired to carry the harvested grapes, so he too eats. -/
namespace Talmud.WorkerEatingFromDetachedProduce
open Catalog

def paragraph12 : List String := ["ואלא", "אדם", "בתלוש", "מנלן", "אמר", "קרא", "(דברים", "כג,", "כו)", "קמה", "קמה", "ב'", "פעמים", "אם", "אינו", "ענין", "לאדם", "במחובר", "תנהו", "ענין", "לאדם", "בתלוש"]
def paragraph13 : List String := ["ר'", "אמי", "אמר", "אדם", "בתלוש", "לא", "צריך", "קרא", "כתיב", "(דברים", "כג,", "כה)", "כי", "תבא", "בכרם", "רעך", "מי", "לא", "עסקינן", "ששכרו", "לכתף", "ואמר", "רחמנא", "ליכול"]

def words : List String := paragraph12 ++ paragraph13
abbrev spareMentions (mentions : Nat) : Nat := mentions - 1
abbrev mayEat (attached hiredToCarry : Bool) : Bool := attached || hiredToCarry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 22).take 5 = ["ר'", "אמי", "אמר", "אדם", "בתלוש"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 9).take 4 = ["קמה", "קמה", "ב'", "פעמים"]) ∧
    (spareMentions 2 = 1 ∧ (n ≥ 2 → spareMentions n ≥ 1)) := by
  refine ⟨by decide, ?_⟩
  unfold spareMentions
  omega

theorem consequence (c : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 38).take 5 = ["מי", "לא", "עסקינן", "ששכרו", "לכתף"]) ∧
    (mayEat false true = true ∧ mayEat true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WorkerEatingFromDetachedProduce
