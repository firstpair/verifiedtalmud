import VerifiedTalmud.Catalog
/-! 123b:1. The first flag marks a cut through the majority of both simanim, the second a cut through only half. On his view the majority of both suffices and half does not. The first flag marks that a mere majority suffices, the second the risk that one will cut only half. The Gemara proposes that with both a decree would apply. -/
namespace Talmud.PinchingAMajorityOfTwo
open Catalog

def words : List String := ["עולת", "העוף", "לרבי", "אלעזר", "ברבי", "שמעון", "ליגזר", "דילמא", "לא", "אתי", "למעבד", "רוב", "שנים"]

abbrev validPinch (majorityOfBoth onlyHalf : Bool) : Bool := majorityOfBoth && !onlyHalf
abbrev decreeWouldApply (majoritySuffices risk : Bool) : Bool := majoritySuffices && risk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 2).take 4 = ["לרבי", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 0).take 6 = ["עולת", "העוף", "לרבי", "אלעזר", "ברבי", "שמעון"]) ∧
    (validPinch true h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 6).take 7 = ["ליגזר", "דילמא", "לא", "אתי", "למעבד", "רוב", "שנים"]) ∧
    (decreeWouldApply m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PinchingAMajorityOfTwo
