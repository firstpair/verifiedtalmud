import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 3a:5. Rabbi derives exemption when two actors split the labor instead of one performing it all.
MODEL: Partition the required stages exclusively, with at least one stage. This excludes simultaneous joint action.
-/
namespace Talmud.JointCompletion
open Catalog

def test (v : Person) (own total : Nat) := v=«rabi» ∧ total=own

theorem bothExempt (a b : Nat) :
    (¬test «rabi» a (a+b) ∧ ¬test «rabi» b (a+b)) ↔ 0<a ∧ 0<b := by
  simp [test] at * <;> omega

theorem uniqueActor (a b : Nat) (h : 0<a+b) (k : test «rabi» a (a+b)) :
    ¬test «rabi» b (a+b) ∧ a>0 ∧ b=0 := by
  simp [test] at * <;> omega

end Talmud.JointCompletion
