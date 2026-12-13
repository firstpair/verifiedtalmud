import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 72b:11-14. A proposed account of Rabbi’s Sabbath ruling treats oven consecration as making earlier baking vulnerable to overnight invalidation.
MODEL: Assume ordered baking and service dates b and s. Test survival of this particular objection to early baking with o marking consecration in the oven. The following challenge to o is left open.
-/
namespace Talmud.OvenConsecrationTiming
open Catalog

def test (v : Person) (o : Prop) (b s : Nat) := v=«rabi» ∧ (b≤s ∧ (o → ¬b<s))

theorem criterion (b s : Nat) :
    test «rabi» False b s ∧ ¬test «rabi» True b s ↔ b<s := by
  simp [test] at * <;> grind

theorem boundary (b s n : Nat) (h : test «rabi» False b s) :
    test «rabi» True (b+n) s ↔ n=s-b := by
  simp [test] at * <;> omega

end Talmud.OvenConsecrationTiming
