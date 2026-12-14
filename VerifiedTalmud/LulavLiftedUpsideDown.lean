import VerifiedTalmud.Catalog
/-! 42a:1. The first flag marks lifting, the second holding it upright. Lifting fulfils the mitzva; Abaye explains the case where he turned it over, so he had not yet fulfilled it. The first flag marks that he already fulfilled the mitzva with it, the second that he carried it out. The exemption applies only before fulfilment. -/
namespace Talmud.LulavLiftedUpsideDown
open Catalog

def words : List String := ["לא", "שנו", "אלא", "שלא", "יצא", "בו", "אבל", "יצא", "בו", "חייב", "הא", "מדאגבהיה", "נפק", "ביה", "אמר", "אביי", "כשהפכו"]

abbrev fulfilledByLifting (lifted upright : Bool) := lifted && upright
abbrev liableForCarrying (fulfilledEarlier carried : Bool) := fulfilledEarlier && carried

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 10).take 4 = ["הא", "מדאגבהיה", "נפק", "ביה"]) ∧
    (fulfilledByLifting true true = true ∧ fulfilledByLifting true false = false ∧ fulfilledByLifting false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (c f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 4 = ["אבל", "יצא", "בו", "חייב"]) ∧
    (liableForCarrying true true = true ∧ liableForCarrying false c = false ∧ liableForCarrying f false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

end Talmud.LulavLiftedUpsideDown
