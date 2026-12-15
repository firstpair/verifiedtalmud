import VerifiedTalmud.Catalog
/-! 67b:6. Meir’s argument treats the imparted flavor as detrimental and the case as prohibited. This defeats a universal permission based on impairment alone. Holding prohibition fixed, the proposed analogy needs a case of actual impairment. -/
namespace Talmud.MeirsInferenceFromVessels
open Catalog

def words : List String := ["מ\"ט", "דר\"מ", "גמר", "מגיעולי", "עובדי", "כוכבים", "גיעולי", "עובדי", "כוכבים", "לאו", "נותן", "טעם", "לפגם", "הוא", "ואסר", "רחמנא", "ה\"נ", "לא", "שנא"]

abbrev objection (impairs prohibited : Bool) := impairs && prohibited

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["דר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 4 = ["גמר", "מגיעולי", "עובדי", "כוכבים"] ∧
     (words.drop 10).take 6 = ["נותן", "טעם", "לפגם", "הוא", "ואסר", "רחמנא"]) ∧
    (objection true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 3 = ["ה\"נ", "לא", "שנא"]) ∧
    (objection i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.MeirsInferenceFromVessels
