import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:12:9. Tanḥum bar Pappus sent two cases. The refusal to sign appeals to a tradition applying one classification to both.
MODEL: Model the reported objection to distinguishing the two cases. Treat correspondence as a question, leaving the contested actual resolution open.
-/
namespace Talmud.AlexandrianReplies
open Catalog

def test (v : Person) (unmarried married : Prop) := v=«rebbi-tanhum-b-pappus» ∧ ((unmarried → married) ∧ (¬unmarried → ¬married))

theorem criterion (u m : Prop) :
    ¬test «rebbi-tanhum-b-pappus» u m ↔ (u ∧ ¬m) ∨ (¬u ∧ m) := by
  simp [test] at * <;> grind

theorem boundary (u m : Prop) (h : ¬test «rebbi-tanhum-b-pappus» u m) :
    test «rebbi-tanhum-b-pappus» (¬u) m ∧ test «rebbi-tanhum-b-pappus» u (¬m) := by
  simp [test] at * <;> grind

end Talmud.AlexandrianReplies
