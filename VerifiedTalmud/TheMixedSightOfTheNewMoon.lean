import VerifiedTalmud.Catalog
/-! 24a:6. Represent two halves by whether each was seen directly in the sky. Compare the proposed full-directness test with a weaker test admitting any direct half. Water, clouds and the lantern are equivalent for this disqualification. Restrict the criterion to the manner of viewing. -/
namespace Talmud.TheMixedSightOfTheNewMoon
open Catalog

def words : List String := ["השתא", "כולו", "אמרת", "לא", "חציו", "מבעיא", "אלא", "ה\"ק", "חציו", "במים", "חציו", "ברקיע", "חציו", "בעבים", "חציו", "ברקיע", "חציו", "בעששית", "חציו", "ברקיע", "אין", "מעידין"]

abbrev direct1535 (first second : Bool) := first && second

theorem textualCase (a b : Bool) :
    ((words.drop 0).take 6 = ["השתא", "כולו", "אמרת", "לא", "חציו", "מבעיא"] ∧
     (words.drop 6).take 6 = ["אלא", "ה\"ק", "חציו", "במים", "חציו", "ברקיע"]) ∧
    (direct1535 a b ≠ (a || b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    ((words.drop 8).take 14 = ["חציו", "במים", "חציו", "ברקיע", "חציו", "בעבים", "חציו", "ברקיע", "חציו", "בעששית", "חציו", "ברקיע", "אין", "מעידין"]) ∧
    (direct1535 a (!a) = false ∧ direct1535 (!a) a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheMixedSightOfTheNewMoon
