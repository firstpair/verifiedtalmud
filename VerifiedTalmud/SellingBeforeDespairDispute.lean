import VerifiedTalmud.Catalog
/-! 68a:20–21. Count the first thief and the second. After despair both hold him liable. -/
namespace Talmud.SellingBeforeDespairDispute
open Catalog

def paragraph20 : List String := ["אלא", "דלא", "משכחת", "דמשלמי", "תרוייהו", "גנב", "ראשון", "וגנב", "שני", "אלא", "בהכי:"]
def paragraph21 : List String := ["איתמר", "המוכר", "לפני", "יאוש", "רב", "נחמן", "אמר", "חייב", "רב", "ששת", "אמר", "פטור"]

def words : List String := paragraph20 ++ paragraph21
abbrev liableFourFive (beforeDespair nahmanView : Bool) := !beforeDespair || nahmanView

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 2 = ["רב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 19).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 6 = ["דמשלמי", "תרוייהו", "גנב", "ראשון", "וגנב", "שני"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 12).take 11 = ["המוכר", "לפני", "יאוש", "רב", "נחמן", "אמר", "חייב", "רב", "ששת", "אמר", "פטור"]) ∧
    (liableFourFive true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SellingBeforeDespairDispute
