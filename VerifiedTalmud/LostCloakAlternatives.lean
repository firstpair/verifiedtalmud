import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 7:5:3. Rabbi Yudan construes the loss as involuntary while the rival reading takes it as negligent.
MODEL: Restrict to mutually exclusive accident and negligence explanations. Encode Yudan’s analogy by exemption from the oath, and the rival by acceptance of value. Do not infer that the two legal effects are exclusive.
-/
namespace Talmud.LostCloakAlternatives
open Catalog

def test (v : Person) (a n e p r : Prop) := v=«rabbi-yudan» ∧ (¬(a ∧ n) ∧ (r ↔ a ∧ e) ∧ (r ∨ n ∧ p))

theorem criterion (a n e p r : Prop) (h : test «rabbi-yudan» a n e p r) :
    (¬r ↔ n) ∧ (¬n → a ∧ e) := by
  simp [test] at * <;> grind

theorem boundary (a n e p r : Prop) (h : test «rabbi-yudan» a n e p r) (q : ¬e) :
    n ∧ p ∧ ¬test «rabbi-yudan» a n e False r := by
  simp [test] at * <;> grind

end Talmud.LostCloakAlternatives
