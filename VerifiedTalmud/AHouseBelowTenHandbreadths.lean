import VerifiedTalmud.Catalog
/-! 11a:1. The preceding comparison concerns reciting Shema with one’s head outside. A permanent structure counts independently of the threshold used for ordinary bed netting. Treat a fixed house and the four-post canopy alike. At ten handbreadths ordinary netting already qualifies, so the difference arises only below ten. -/
namespace Talmud.AHouseBelowTenHandbreadths
open Catalog

def words : List String := ["ובית", "נמי", "אע\"פ", "שאין", "גבוה", "עשרה", "כיון", "דקביע", "אוהלא", "הוא", "דלא", "גרע", "מקינופות"]

abbrev tent908 (fixed : Bool) (height : Nat) := fixed = true ∨ 10 ≤ height

theorem textualCase (h : Nat) :
    ((words.drop 2).take 8 = ["אע\"פ", "שאין", "גבוה", "עשרה", "כיון", "דקביע", "אוהלא", "הוא"]) ∧
    (h < 10 → tent908 true h ∧ ¬ tent908 false h) := by
  refine ⟨by decide, ?_⟩
  simp [tent908] <;> omega

theorem consequence (h : Nat) :
    ((words.drop 10).take 3 = ["דלא", "גרע", "מקינופות"]) ∧
    ((tent908 true h ∧ ¬ tent908 false h) ↔ h < 10) := by
  refine ⟨by decide, ?_⟩
  simp [tent908] <;> omega

end Talmud.AHouseBelowTenHandbreadths
