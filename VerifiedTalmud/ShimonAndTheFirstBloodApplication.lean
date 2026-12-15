import VerifiedTalmud.Catalog
/-! 46a:1. Count qualifying offerings whose blood was applied on the nazirite’s behalf. The pair records wine and corpse impurity respectively. Additional applications preserve both permissions. -/
namespace Talmud.ShimonAndTheFirstBloodApplication
open Catalog

def words : List String := ["רבי", "שמעון", "אומר", "כיון", "שנזרק", "עליו", "אחד", "מן", "הדמים", "הותר", "הנזיר", "לשתות", "ביין", "ולהיטמא", "למתים:"]

abbrev released (applications : Nat) := 1 ≤ applications
abbrev both (n : Nat) := (released n, released n)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 9 = ["רבי", "שמעון", "אומר", "כיון", "שנזרק", "עליו", "אחד", "מן", "הדמים"]) ∧
    (¬ released n ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold released
  omega

theorem consequence (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 6 = ["הותר", "הנזיר", "לשתות", "ביין", "ולהיטמא", "למתים:"]) ∧
    ((both (n+1)).1 ∧ (both (n+1)).2) := by
  refine ⟨by decide, ?_⟩
  change 1 ≤ n+1 ∧ 1 ≤ n+1; omega

end Talmud.ShimonAndTheFirstBloodApplication
