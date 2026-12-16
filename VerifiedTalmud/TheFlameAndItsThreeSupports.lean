import VerifiedTalmud.Catalog
/-! 47a:1. Rava introduces the answer at the end of 46b. With lamp, oil and wick all supporting the flame, each inherits its status. True records a restriction arising from support. With no restricted flame the support argument alone establishes no restriction, whatever the arrangement. -/
namespace Talmud.TheFlameAndItsThreeSupports
open Catalog

def words : List String := ["הנח", "לנר", "שמן", "ופתילה", "הואיל", "דנעשה", "בסיס", "לדבר", "האסור"]

abbrev base843 (lamp oil wick : Bool) (flame : Bool) := (lamp && flame, oil && flame, wick && flame)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["הנח", "לנר"]) else
  false

theorem textualCase (flame : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["הנח", "לנר", "שמן", "ופתילה"]) ∧
    (base843 true true true flame = (flame, flame, flame)) := by
  refine ⟨by decide, ?_⟩
  cases flame <;> decide

theorem consequence (l o w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["הואיל", "דנעשה", "בסיס", "לדבר", "האסור"]) ∧
    (base843 l o w false = (false, false, false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases o <;> cases w <;> decide

end Talmud.TheFlameAndItsThreeSupports
