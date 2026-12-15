import VerifiedTalmud.Catalog
/-! 34b:3. Model only the stronger-party rule here as two strict comparisons between natural ranks. Keep the question of which legal rule applies to the deeds open. -/
namespace Talmud.CompetingAncestralClaimsAndSameDayDeeds
open Catalog

def words : List String := ["זה", "אומר", "של", "אבותי", "וזה", "אומר", "של", "אבותי", "אמר", "רב", "נחמן", "כל", "דאלים", "גבר", "ומאי", "שנא", "משני", "שטרות", "היוצאין", "ביום", "אחד"]

abbrev prevailingStrength (left right : Nat) := (right < left, left < right)
abbrev datedPriority (left right : Nat) := left < right

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (l r : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 14 = ["זה", "אומר", "של", "אבותי", "וזה", "אומר", "של", "אבותי", "אמר", "רב", "נחמן", "כל", "דאלים", "גבר"]) ∧
    (¬ ((prevailingStrength l r).1 ∧ (prevailingStrength l r).2)) := by
  refine ⟨by decide, ?_⟩
  unfold prevailingStrength
  omega

theorem consequence (d : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 14).take 7 = ["ומאי", "שנא", "משני", "שטרות", "היוצאין", "ביום", "אחד"]) ∧
    (¬ datedPriority d d) := by
  refine ⟨by decide, ?_⟩
  unfold datedPriority
  omega

end Talmud.CompetingAncestralClaimsAndSameDayDeeds
