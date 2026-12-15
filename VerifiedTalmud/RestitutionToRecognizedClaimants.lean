import VerifiedTalmud.Catalog
/-! 94b:14. Model direct return to identifiable victims with distinct claims. Difficulty of repentance does not reduce those amounts. Zero in the direct-return column does not cancel any duty concerning an unidentified victim. The passage here specifies only those recognized. -/
namespace Talmud.RestitutionToRecognizedClaimants
open Catalog

def words : List String := ["ת\"ש", "הרועים", "והגבאין", "והמוכסין", "תשובתן", "קשה", "ומחזירין", "למכירין"]

abbrev repay75 (known : Bool) (amount : Nat) := if known then amount else 0

theorem textualCase (x y : Nat) :
    ((words.drop 1).take 7 = ["הרועים", "והגבאין", "והמוכסין", "תשובתן", "קשה", "ומחזירין", "למכירין"]) ∧
    (repay75 true x + repay75 true y = x + y) := by
  refine ⟨by decide, ?_⟩
  simp [repay75]

theorem consequence (x y : Nat) :
    ((words.drop 4).take 4 = ["תשובתן", "קשה", "ומחזירין", "למכירין"]) ∧
    (x + y - (repay75 true x + repay75 false y) = y) := by
  refine ⟨by decide, ?_⟩
  simp [repay75]

end Talmud.RestitutionToRecognizedClaimants
