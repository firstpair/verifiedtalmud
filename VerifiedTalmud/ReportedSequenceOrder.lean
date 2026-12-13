import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 70a:22. Rabbi Yoḥanan limits the six-part statement to its listed order.
MODEL: Analyze strict precedence alone on integer instants. No inference about health or any outcome.
-/
namespace Talmud.ReportedSequenceOrder
open Catalog

def test (v : Person) (a b c d e f : Nat) := v=«rabbi-yochanan-b-napacha» ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f

theorem criterion (a b c d e f : Nat) (h : test «rabbi-yochanan-b-napacha» a b c d e f) :
    5≤f-a ∧ ¬test «rabbi-yochanan-b-napacha» a c b d e f := by
  simp [test] at * <;> grind

theorem boundary (a b c d e f : Nat) (h : test «rabbi-yochanan-b-napacha» a b c d e f) :
    f=a+5 ↔ b=a+1 ∧ c=b+1 ∧ d=c+1 ∧ e=d+1 ∧ f=e+1 := by
  simp [test] at * <;> grind

end Talmud.ReportedSequenceOrder
