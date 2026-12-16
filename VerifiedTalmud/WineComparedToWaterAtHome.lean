import VerifiedTalmud.Catalog
/-! 65b:1. The positive clause names blessing. The elliptical alternative repeats the negative particle for condition and consequence. Use the preceding identification of wine on 65a. In the saying the condition also requires abundance comparable to water. -/
namespace Talmud.WineComparedToWaterAtHome
open Catalog

def words : List String := ["אי", "נשפך", "בביתו", "כמים", "איכא", "ברכה", "ואי", "לא", "לא"]

abbrev tail145 := words.drop 6
abbrev branches145 := (words.drop 4).take 2
abbrev reading145 (wine abundant : Bool) := wine && abundant

theorem textualCase  :
    ((words.drop 0).take 6 = ["אי", "נשפך", "בביתו", "כמים", "איכא", "ברכה"] ∧
     (words.drop 6).take 3 = ["ואי", "לא", "לא"]) ∧
    (branches145 = ["איכא","ברכה"] ∧ tail145 = ["ואי","לא","לא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 1).take 3 = ["נשפך", "בביתו", "כמים"]) ∧
    (reading145 true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WineComparedToWaterAtHome
