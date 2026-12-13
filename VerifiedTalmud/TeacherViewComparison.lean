import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 13b:5. Rabbi attributes his advantage over colleagues to seeing Rabbi Meir from behind and imagines greater sharpness face to face.
MODEL: Represent the reported and counterfactual comparisons by an arbitrary integer-valued rank in ascending order, with no empirical scale.
-/
namespace Talmud.TeacherViewComparison
open Catalog

def test (v w : Person) (c b f : Nat) := v=«rabi» ∧ w=«rabbi-meir» ∧ (c<b ∧ b<f)

theorem criterion (c b f : Nat) (q : test «rabi» «rabbi-meir» c b f) :
    c+2≤f ∧ f-c=(b-c)+(f-b) := by
  simp [test,«rabi»,«rabbi-meir»] at * <;> grind

theorem boundary (c b f x : Nat) (q : test «rabi» «rabbi-meir» c b f) (k : test «rabi» «rabbi-meir» c x f) (h : f=c+2) :
    x=b ∧ b=c+1 := by
  simp [test,«rabi»,«rabbi-meir»] at * <;> grind

end Talmud.TeacherViewComparison
