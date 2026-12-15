import VerifiedTalmud.Catalog
/-! 37b:11–12. Use half-units so the total is twice a positive amount. Compare the two mutually exclusive accounts of paternity. Use an even number of units and constrain the child and the yavam to equal shares summing to the estate. -/
namespace Talmud.EqualDivisionAgainstTwoExclusiveInheritanceClaims
open Catalog

def paragraph11 : List String := ["ספק", "ויבם", "שבאו", "לחלוק", "בנכסי", "מיתנא"]
def paragraph12 : List String := ["ספק", "אמר", "אנא", "בר", "מיתנא", "הוא", "ונכסי", "דידי", "הוא", "ויבם", "אמר", "את", "בראי", "דידי", "את", "ולית", "לך", "ולא", "מידי", "בנכסי", "הוי", "ממון", "המוטל", "בספק", "וממון", "המוטל", "בספק", "חולקין"]

def words : List String := paragraph11 ++ paragraph12
abbrev claim (sonOfDeceased : Bool) (estate : Nat) := if sonOfDeceased then estate else 0
abbrev share (estate : Nat) := estate / 2

theorem textualCase (n : Nat) :
    ((words.drop 8).take 7 = ["אנא", "בר", "מיתנא", "הוא", "ונכסי", "דידי", "הוא"] ∧
     (words.drop 17).take 8 = ["את", "בראי", "דידי", "את", "ולית", "לך", "ולא", "מידי"]) ∧
    (0 < n → claim false (2*n) < share (2*n) ∧ share (2*n) < claim true (2*n)) := by
  refine ⟨by decide, ?_⟩
  simp [claim, share] <;> omega

theorem consequence (a b n : Nat) :
    ((words.drop 26).take 8 = ["הוי", "ממון", "המוטל", "בספק", "וממון", "המוטל", "בספק", "חולקין"]) ∧
    (a + b = 2*n → a = b → a = share (2*n) ∧ b = share (2*n)) := by
  refine ⟨by decide, ?_⟩
  unfold share
  omega

end Talmud.EqualDivisionAgainstTwoExclusiveInheritanceClaims
