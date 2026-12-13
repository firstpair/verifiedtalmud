import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 77a:6-7. Abaye challenges Rav Yosef’s proposal to exclude three laymen because the procedure resembles judgment.
MODEL: For an otherwise valid Sabbath request compare a single expert with a full lay panel of three. Assume the procedural distinctions cited by Abaye answer the appearance concern. Model available routes rather than new authority to appoint judges.
-/
namespace Talmud.SabbathLayPanel
open Catalog

def test (v w : Person) (e r : Prop) (n : Nat) := v=«rav-yosef-b-chiyya» ∧ w=«abaye» ∧ (e ∨ r ∧ 3≤n)

theorem criterion (e : Prop) (n : Nat) :
    test «rav-yosef-b-chiyya» «abaye» e True n ∧ ¬test «rav-yosef-b-chiyya» «abaye» e False n ↔ ¬e ∧ 3≤n := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem boundary (e r : Prop) (n : Nat) :
    test «rav-yosef-b-chiyya» «abaye» e r (n+1) ∧ ¬test «rav-yosef-b-chiyya» «abaye» e r n ↔ ¬e ∧ r ∧ n=2 := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.SabbathLayPanel
