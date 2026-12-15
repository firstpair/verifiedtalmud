import VerifiedTalmud.Catalog
/-! 34b:18. The final word marks a received tradition. Its substance follows on Bekhorot 35a:1. Assume the case of invisible damage described on 35a. The first flag records the original actor’s liability and the second selects the son instead. -/
namespace Talmud.AbayesTraditionOnTheUnpaidPenalty
open Catalog

def words : List String := ["אמר", "אביי", "נקטינן"]

abbrev speaker := «abaye»
abbrev penalized (actor son : Bool) := actor && !son

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["אמר", "אביי", "נקטינן"]) ∧
    (speaker = «abaye» ∧ words.drop 2 = ["נקטינן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["אמר", "אביי", "נקטינן"]) ∧
    (penalized a true = false ∧ penalized a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AbayesTraditionOnTheUnpaidPenalty
