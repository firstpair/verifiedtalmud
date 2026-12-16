import VerifiedTalmud.Catalog
/-! 88b:23. The corrected report continues on 89a. In the two household case the residents who dug the pit may pour while the others may not. Rava permits both households with a shared eiruv. This changes the result for the household that did not dig. -/
namespace Talmud.RavasRevisedCourtyardReport
open Catalog

def words : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "רבא"]

abbrev mayPour156 (joint dug : Bool) := joint || dug

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אלא", "אי", "איתמר", "הכי", "איתמר"]) ∧
    (mayPour156 false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 2 = ["אמר", "רבא"]) ∧
    (mayPour156 true d ≠ mayPour156 false d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RavasRevisedCourtyardReport
