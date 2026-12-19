import VerifiedTalmud.Catalog
/-! 73b:16–17. Abaye allows a single responding set to reverse the order of injuries and also establish that the original witnesses were elsewhere. Mere disagreement over order lacks the second component. Given the combined reading in the last clause, the same reading of the opening follows if the mechanisms agree. Without that premise the opening could describe a contradiction alone. -/
namespace Talmud.ReversalAndAlibi
open Catalog

def paragraph16 : List String := ["דאפכינהו", "ואזמינהו"]
def paragraph17 : List String := ["ממאי"]

def words : List String := paragraph16 ++ paragraph17
def context73bp15 : List String := ["אמר", "אביי", "לא"]
def context74ap1 : List String := ["מדסיפא", "במיפך", "והזמה", "רישא", "נמי", "במיפך", "והזמה"]
def response (oppositeOrder alibi : Bool) := oppositeOrder && alibi
def parallelCases (first last : Bool) := first = last
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context73bp15.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (r a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["דאפכינהו", "ואזמינהו"]) ∧
    (response r a = true ↔ r = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 1 = ["ממאי"]) ∧
    (((context74ap1.drop 0).take 7 = ["מדסיפא", "במיפך", "והזמה", "רישא", "נמי", "במיפך", "והזמה"]) ∧ ((parallelCases f (response true true) → f = true) ∧ response true false ≠ response true true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> simp [parallelCases, response]

end Talmud.ReversalAndAlibi
