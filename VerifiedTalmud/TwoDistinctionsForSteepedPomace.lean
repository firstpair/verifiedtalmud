import VerifiedTalmud.Catalog
/-! 97a:6–7. Number steepings from one. Use the preceding anonymous three-steeping limit for monetary sanctity. The preceding anonymous first-steeping restriction applies to certain tithe. Demai is permitted throughout. -/
namespace Talmud.TwoDistinctionsForSteepedPomace
open Catalog

def paragraph6 : List String := ["ורמינהי", "של", "הקדש", "לעולם", "אסור", "ושל", "מעשר", "לעולם", "מותר", "קשיא", "הקדש", "אהקדש", "קשיא", "מעשר", "אמעשר"]
def paragraph7 : List String := ["הקדש", "אהקדש", "לא", "קשיא", "כאן", "בקדושת", "הגוף", "כאן", "בקדושת", "דמים", "מעשר", "אמעשר", "נמי", "לא", "קשיא", "כאן", "במעשר", "ודאי", "כאן", "במעשר", "דמאי"]

def words : List String := paragraph6 ++ paragraph7
abbrev forbidden (intrinsic : Bool) (n : Nat) := intrinsic = true ∨ n ≤ 3
abbrev titheRestricted (certain : Bool) (n : Nat) := certain = true ∧ n = 1

theorem textualCase (n : Nat) :
    ((words.drop 1).take 4 = ["של", "הקדש", "לעולם", "אסור"] ∧
     (words.drop 19).take 6 = ["כאן", "בקדושת", "הגוף", "כאן", "בקדושת", "דמים"]) ∧
    ((forbidden true n ∧ ¬ forbidden false n) ↔ 4 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [forbidden] <;> omega

theorem consequence (n : Nat) :
    ((words.drop 25).take 11 = ["מעשר", "אמעשר", "נמי", "לא", "קשיא", "כאן", "במעשר", "ודאי", "כאן", "במעשר", "דמאי"]) ∧
    ((titheRestricted true n ∧ ¬ titheRestricted false n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [titheRestricted]

end Talmud.TwoDistinctionsForSteepedPomace
