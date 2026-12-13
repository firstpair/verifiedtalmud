import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 12b:17-18. Rav Shimi bar Ashi’s testimony rule is sharpened from before versus after sunrise to before versus during.
MODEL: Use a nonempty sunrise interval starting at s and ending just before e. For a first report strictly before sunrise compare second reports excluded under both formulations.
-/
namespace Talmud.SunriseContradiction
open Catalog

def test (v : Person) (b : Prop) (s e x : Nat) := v=«rav-shimi-b-ashi» ∧ (s<e ∧ (b ∧ s≤x ∨ ¬b ∧ e≤x))

theorem criterion (s e x : Nat) :
    test «rav-shimi-b-ashi» True s e x ∧ ¬test «rav-shimi-b-ashi» False s e x ↔ s≤x ∧ x<e := by
  simp [test] at * <;> grind

theorem boundary (s e x k : Nat) (q : test «rav-shimi-b-ashi» True s e x) (h : ¬test «rav-shimi-b-ashi» False s e x) :
    test «rav-shimi-b-ashi» False s e (x+k) ↔ 0<k ∧ e-x≤k := by
  simp [test] at * <;> grind

end Talmud.SunriseContradiction
