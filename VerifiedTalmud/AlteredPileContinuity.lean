import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 10a:12-15. Rabbi Yehuda HaNasi’s treatment of the changed piles preserves one maneh in the two monetary cases.
MODEL: Model his reading as maximum survival of original units in a homogeneous pile, extending only the accounting pattern rather than a general rule on lost funds.
-/
namespace Talmud.AlteredPileContinuity
open Catalog

def test (v : Person) (a b x : Nat) := v=«rabi» ∧ (x=min a b)

theorem criterion (a b x : Nat) (q : test «rabi» a b x) :
    a-x=a-b ∧ b-x=b-a := by
  simp [test] at * <;> grind

theorem boundary (a b x : Nat) (q : test «rabi» a b x) :
    test «rabi» b a x ∧ (x=0 ↔ a=0 ∨ b=0) := by
  simp [test] at * <;> grind

end Talmud.AlteredPileContinuity
