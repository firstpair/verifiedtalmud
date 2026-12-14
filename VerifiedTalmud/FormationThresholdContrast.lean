import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 10a:11-12. Rav Ashi’s explanation invokes Rabbi Yishmael’s two formation thresholds.
MODEL: Read forty-one and eighty-one as the cited legal cutoffs. The flag selects the later threshold. Hold the separate blood-related question aside.
-/
namespace Talmud.FormationThresholdContrast
open Catalog

def test (v w : Person) (b : Prop) (n : Nat) := v=«rav-ashi» ∧ w=«rabbi-yishmael-b-elisha» ∧ ((b ∧ 81≤n) ∨ (¬b ∧ 41≤n))

theorem criterion (n : Nat) :
    test «rav-ashi» «rabbi-yishmael-b-elisha» False n ∧ ¬test «rav-ashi» «rabbi-yishmael-b-elisha» True n ↔ 41≤n ∧ n≤80 := by
  simp [test,«rav-ashi»,«rabbi-yishmael-b-elisha»] at * <;> grind

theorem boundary (n : Nat) :
    test «rav-ashi» «rabbi-yishmael-b-elisha» False n ↔ test «rav-ashi» «rabbi-yishmael-b-elisha» True (n+40) := by
  simp [test,«rav-ashi»,«rabbi-yishmael-b-elisha»] at * <;> grind

end Talmud.FormationThresholdContrast
