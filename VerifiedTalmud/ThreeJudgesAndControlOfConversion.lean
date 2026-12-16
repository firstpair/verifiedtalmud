import VerifiedTalmud.Catalog
/-! 62b:1. Count eligible judges available at the chosen time. The passage derives a three-person judgment from the term for law. As a counterexample let two judges be available initially and one more later. The necessary panel can be assembled at some time without being at the applicant’s disposal at every time. -/
namespace Talmud.ThreeJudgesAndControlOfConversion
open Catalog

def words : List String := ["גר", "צריך", "שלשה", "מ\"ט", "(ויקרא", "כד,", "כב)", "משפט", "כתיב", "ביה", "כדין", "מי", "יימר", "דמזדקקו", "ליה", "הני", "תלתא"]

abbrev panel175 (available : Nat) := 3 ≤ available

theorem textualCase (n : Nat) :
    ((words.drop 0).take 3 = ["גר", "צריך", "שלשה"] ∧
     (words.drop 7).take 4 = ["משפט", "כתיב", "ביה", "כדין"]) ∧
    ((¬ panel175 n ∧ panel175 (n+1)) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold panel175
  omega

theorem consequence  :
    ((words.drop 11).take 6 = ["מי", "יימר", "דמזדקקו", "ליה", "הני", "תלתא"]) ∧
    (∃ a : Nat → Nat, (∃ t, panel175 (a t)) ∧ ¬ (∀ t, panel175 (a t))) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun t => t+2, ⟨1, by decide⟩, fun h => (by decide : ¬ panel175 2) (h 0)⟩

end Talmud.ThreeJudgesAndControlOfConversion
