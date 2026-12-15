import VerifiedTalmud.Catalog
/-! 91a:1. He addresses the surrounding fat. Without the additional practice its stated permissibility leaves it available for eating. The practice prevents consumption while the underlying permission in this example is held fixed. -/
namespace Talmud.AshiOnTheFatAroundTheSinew
open Catalog

def words : List String := ["רב", "אשי", "אמר", "לא", "נצרכא", "אלא", "לשמנו", "דתניא", "שמנו", "מותר", "וישראל", "קדושים", "נהגו", "בו", "איסור"]

abbrev eaten (permitted abstain : Bool) := permitted && !abstain

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 4 = ["לא", "נצרכא", "אלא", "לשמנו"] ∧
     (words.drop 8).take 2 = ["שמנו", "מותר"]) ∧
    (eaten true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 10).take 5 = ["וישראל", "קדושים", "נהגו", "בו", "איסור"]) ∧
    (eaten true a = !a ∧ eaten true true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AshiOnTheFatAroundTheSinew
