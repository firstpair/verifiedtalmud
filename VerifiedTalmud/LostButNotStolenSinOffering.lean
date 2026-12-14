import VerifiedTalmud.Catalog
/-! 22b:4. The flags mark a lost, a stolen and a robbed animal; the tradition applies the rule of a lost sin-offering only to an animal that was lost. A robbed animal is likewise excluded; and an animal never lost is not left to die under this rule. -/
namespace Talmud.LostButNotStolenSinOffering
open Catalog

def words : List String := ["אמר", "אביי", "נקטינן", "אבידה", "ולא", "גנובה", "אבידה", "ולא", "גזולה"]

abbrev leftToDie (lost stolen robbed : Bool) := lost && !stolen && !robbed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 3 = ["אבידה", "ולא", "גנובה"]) ∧
    (leftToDie true true false = false ∧ leftToDie true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 3 = ["אבידה", "ולא", "גזולה"]) ∧
    (leftToDie true false true = false ∧ leftToDie false s r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.LostButNotStolenSinOffering
