import VerifiedTalmud.Catalog
/-! 51a:13. Compare explicit coverage alone under the proposed restriction. Hold the other conditions fixed. Model the conclusion by combining the priestly case regardless of partner with the independently derived paternal case attributed to Rava. -/
namespace Talmud.SeparateGroundsInThePriestsDaughterVerse
open Catalog

def words : List String := ["איצטריך", "סד\"א", "קרא", "לאפוקי", "מדרבא", "מדגלי", "רחמנא", "בבת", "כהן", "ולא", "בבת", "ישראל", "קמ\"ל"]

abbrev explicitCase (priest fatherOnly father : Bool) := priest && (!fatherOnly || father)
abbrev combinedGrounds (priest father : Bool) := explicitCase priest false father || father

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["מדרבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["איצטריך", "סד\"א", "קרא", "לאפוקי", "מדרבא"] ∧
     (words.drop 5).take 7 = ["מדגלי", "רחמנא", "בבת", "כהן", "ולא", "בבת", "ישראל"]) ∧
    (explicitCase p true true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 1 = ["קמ\"ל"]) ∧
    (combinedGrounds p f = true ↔ p = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.SeparateGroundsInThePriestsDaughterVerse
