import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 108b:9-12. The baraita contrasts a single smaller replacement with two equal in total. Rabbi raises a separate objection about mixing.
MODEL: Use the baraita’s value reading and test the stated objection alone. Leave the conflicting account of the Rabbis distinct.
-/
namespace Talmud.RedemptionPair
open Catalog

def test (v : Person) (a b target : Nat) (mix : Prop) := v=«rabi» ∧ a+b=target ∧ mix

theorem shortfall (a b t : Nat) (h : a<t) :
    test «rabi» a b t True ↔ b=t-a := by
  simp [test] at * <;> omega

theorem necessity (a b t : Nat) :
    ¬test «rabi» a b t False ∧ (test «rabi» a b t True ↔ a+b=t) := by
  simp [test] at * <;> grind

end Talmud.RedemptionPair
