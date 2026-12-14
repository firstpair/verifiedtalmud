import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 14a:9-10. The two versions of Rabbi Zeira’s explanation diverge on finding a crushed louse.
MODEL: Model whether the alternative source remains possible, not whether it actually caused the stain. The examined reading excludes it, the narrowness reading allows it only with this evidence.
-/
namespace Talmud.CrushedLouseEvidence
open Catalog

def test (v : Person) (e c p : Prop) := v=«rav-zera» ∧ ((p ↔ ¬e ∧ c))

theorem criterion (c p : Prop) :
    ¬(test «rav-zera» True c p ↔ test «rav-zera» False c p) ↔ c := by
  simp [test] at * <;> grind

theorem boundary (e p : Prop) :
    test «rav-zera» e False p ∧ test «rav-zera» e True p ↔ e ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.CrushedLouseEvidence
