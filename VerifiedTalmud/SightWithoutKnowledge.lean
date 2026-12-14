import VerifiedTalmud.Catalog
/-! 33b:16–17. The flags record that the witnesses saw the money counted and that they know the debt is outstanding. The witnesses heard the admission but did not see the loan. -/
namespace Talmud.SightWithoutKnowledge
open Catalog

def paragraph16 : List String := ["ראיה", "בלא", "ידיעה", "כיצד", "מנה", "מניתי", "לך", "בפני", "פלוני", "ופלוני", "יבואו", "פלוני", "ופלוני", "ויעידו", "זו", "היא", "ראיה", "בלא", "ידיעה"]
def paragraph17 : List String := ["ידיעה", "בלא", "ראיה", "כיצד", "מנה", "הודיתה", "לי", "בפני", "פלוני", "ופלוני", "יבואו", "פלוני", "ופלוני", "ויעידו", "זו", "היא", "ידיעה", "בלא", "ראיה"]

def words : List String := paragraph16 ++ paragraph17
abbrev sightOnly (saw knowsDebt : Bool) := saw && !knowsDebt
abbrev knowledgeOnly (saw knows : Bool) := knows && !saw

theorem textualCase (s k : Bool) :
    ((words.drop 4).take 6 = ["מנה", "מניתי", "לך", "בפני", "פלוני", "ופלוני"]) ∧
    (sightOnly s k = true ↔ s = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

theorem consequence (s k : Bool) :
    ((words.drop 23).take 6 = ["מנה", "הודיתה", "לי", "בפני", "פלוני", "ופלוני"]) ∧
    (knowledgeOnly s k = true ↔ k = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

end Talmud.SightWithoutKnowledge
