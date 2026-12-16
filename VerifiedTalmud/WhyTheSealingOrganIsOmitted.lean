import VerifiedTalmud.Catalog
/-! 48a:13. The same five words conclude both the initial explanation and its application to the lung case. Use distinct organ identifiers for the chest wall and lung. A case caused by the lung fails the same-organ requirement for listing a wall perforation even when disqualification is assumed. -/
namespace Talmud.WhyTheSealingOrganIsOmitted
open Catalog

def words : List String := ["אלא", "כי", "ניקבה", "דלאו", "מיניה", "מיטרפא", "לא", "קתני", "ה\"נ", "כיון", "דלאו", "מיניה", "מיטרפא", "לא", "קתני"]

abbrev first163 := (words.drop 3).take 5
abbrev sameOrgan163 (hole cause : Nat) := hole = cause

theorem textualCase  :
    ((words.drop 1).take 7 = ["כי", "ניקבה", "דלאו", "מיניה", "מיטרפא", "לא", "קתני"] ∧
     (words.drop 8).take 7 = ["ה\"נ", "כיון", "דלאו", "מיניה", "מיטרפא", "לא", "קתני"]) ∧
    (first163 = words.drop 10 ∧ words.drop 10 = ["דלאו","מיניה","מיטרפא","לא","קתני"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (wall lung : Nat) :
    ((words.drop 9).take 6 = ["כיון", "דלאו", "מיניה", "מיטרפא", "לא", "קתני"]) ∧
    (wall ≠ lung → ¬ sameOrgan163 wall lung ∧ sameOrgan163 lung lung) := by
  refine ⟨by decide, ?_⟩
  unfold sameOrgan163
  omega

end Talmud.WhyTheSealingOrganIsOmitted
