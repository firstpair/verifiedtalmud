import VerifiedTalmud.Catalog
/-! 29b:18. The formula marks a question as definitely arising. The terms of the dilemma and its resolution follow on 30a. Use Gittin 30a:1 as context. Compare requiring the first agent’s presence with allowing appointment either way. -/
namespace Talmud.RavasDefiniteQuestionAboutTheSecondAgent
open Catalog

def words : List String := ["אמר", "רבא", "הא", "ודאי", "קא", "מיבעיא", "לן"]

abbrev teacher := «rava»
abbrev question := words.drop 2
abbrev passes (requiresPresence present : Bool) := !requiresPresence || present

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["אמר", "רבא", "הא", "ודאי", "קא", "מיבעיא", "לן"]) ∧
    (teacher = «rava» ∧ question = ["הא","ודאי","קא","מיבעיא","לן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["הא", "ודאי", "קא", "מיבעיא", "לן"]) ∧
    (passes true p ≠ passes false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavasDefiniteQuestionAboutTheSecondAgent
