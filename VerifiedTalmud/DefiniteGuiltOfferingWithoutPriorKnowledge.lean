import VerifiedTalmud.Catalog
/-! 22b:22–23. A provisional one while uncertain and a definite one once he knows: two. The first flag marks knowledge at the outset, the second knowledge later. A definite guilt offering does not require knowledge at the outset. -/
namespace Talmud.DefiniteGuiltOfferingWithoutPriorKnowledge
open Catalog

def paragraph22 : List String := ["סוף", "סוף", "כי", "מתידע", "ליה", "בעי", "לאיתויי", "אשם", "ודאי"]
def paragraph23 : List String := ["אמר", "רבא", "מדברי", "שניהם", "נלמד", "אשם", "ודאי", "לא", "בעי", "ידיעה", "לכתחלה:"]

def words : List String := paragraph22 ++ paragraph23
abbrev offerings (uncertainFirst knowsLater : Bool) : Nat := (if uncertainFirst then 1 else 0) + (if knowsLater then 1 else 0)
abbrev validDefinite (knewAtStart learnedLater : Bool) : Bool := knewAtStart || learnedLater

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["כי", "מתידע", "ליה", "בעי", "לאיתויי", "אשם", "ודאי"]) ∧
    (offerings true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 5 = ["אשם", "ודאי", "לא", "בעי", "ידיעה"]) ∧
    (validDefinite false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DefiniteGuiltOfferingWithoutPriorKnowledge
