import VerifiedTalmud.Catalog
/-! 12b:1. Encode the aligned description of the immediate bow as one step. The second entry counts stages of rising. Count at least two stages for the gradual rise in the aligned explanation. These are qualitative stages without a fixed duration. -/
namespace Talmud.TheTwoTemposOfRavSheshetsBow
open Catalog

def words : List String := ["רב", "ששת", "כי", "כרע", "כרע", "כחיזרא", "כי", "קא", "זקיף", "זקיף", "כחיויא:"]

abbrev phases (rise : Nat) := [1, rise]

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 2).take 4 = ["כי", "כרע", "כרע", "כחיזרא"]) ∧
    ((phases n).head? = some 1) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 6).take 5 = ["כי", "קא", "זקיף", "זקיף", "כחיויא:"]) ∧
    (2 ≤ n → 1 + n > 2 * 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheTwoTemposOfRavSheshetsBow
