import VerifiedTalmud.Catalog
/-! 14b:1. The flag says whether one follows Rabbi Yoḥanan. Rabbi Yoḥanan: it negates; Reish Lakish: it does not. -/
namespace Talmud.ImpureDuringLeprosy
open Catalog

def words : List String := ["נטמא", "בימי", "צרעתו", "ר'", "יוחנן", "אמר", "סותר", "ריש", "לקיש", "אמר", "אינו", "סותר"]

abbrev negates2762 (yohanan : Bool) : Bool := yohanan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["ר'", "יוחנן", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 3 = ["ריש", "לקיש", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 3 = ["נטמא", "בימי", "צרעתו"]) ∧
    (negates2762 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 9 = ["ר'", "יוחנן", "אמר", "סותר", "ריש", "לקיש", "אמר", "אינו", "סותר"]) ∧
    (negates2762 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureDuringLeprosy
