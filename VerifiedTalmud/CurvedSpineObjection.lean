import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 24a:15. Rav answers the inference of viability from Rabbi Hanina ben Antigonus’s disqualification by interpreting the appearance as curvature.
MODEL: Model literal duplication and curvature as alternative readings. Assume the cited priest is living and exclusion is consistent with either description. Test incompatibility only with literal duplication.
-/
namespace Talmud.CurvedSpineObjection
open Catalog

def test (v w : Person) (l c a : Prop) := v=«rav» ∧ w=«rabbi-hanina-b-antigonos» ∧ ((l ∨ c) ∧ ¬(l ∧ c) ∧ a ∧ (l → ¬a))

theorem criterion (l c a : Prop) (h : test «rav» «rabbi-hanina-b-antigonos» l c a) :
    c ∧ ¬l ∧ ¬test «rav» «rabbi-hanina-b-antigonos» c l a := by
  simp [test,«rav»,«rabbi-hanina-b-antigonos»] at * <;> grind

theorem boundary (l c : Prop) :
    ¬test «rav» «rabbi-hanina-b-antigonos» l c False ∧ (test «rav» «rabbi-hanina-b-antigonos» l c True ↔ c ∧ ¬l) := by
  simp [test,«rav»,«rabbi-hanina-b-antigonos»] at * <;> grind

end Talmud.CurvedSpineObjection
