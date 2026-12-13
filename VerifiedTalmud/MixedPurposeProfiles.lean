import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 5:3:5. Rabbi Simlai asks how a mixture of purposes differs from a mixture of eligible and ineligible eaters. His interlocutor gives three distinguishing features.
MODEL: Use only the two profiles given in the reply, with the positive separability clause present in Hebrew. Do not generalize to all ritual defects.
-/
namespace Talmud.MixedPurposeProfiles
open Catalog

def test (v : Person) (intrinsic separable universal : Prop) := v=«rabbi-simlai» ∧ ((intrinsic ∧ ¬separable ∧ universal) ∨ (¬intrinsic ∧ separable ∧ ¬universal))

theorem criterion (i s u : Prop) (h : test «rabbi-simlai» i s u) :
    (i ↔ u) ∧ (s ↔ ¬u) := by
  simp [test] at * <;> grind

theorem boundary (i s u a b : Prop) (h : test «rabbi-simlai» i s u) (k : test «rabbi-simlai» a s b) :
    (i ↔ a) ∧ (u ↔ b) := by
  simp [test] at * <;> grind

end Talmud.MixedPurposeProfiles
