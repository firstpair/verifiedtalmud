import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 42b:14-18. Resh Lakish reconciles Rabbi Akiva’s inheritance statements by putting ransom among prospective assets.
MODEL: Partition an illustrative estate into already held property and a later ransom. Compare the husband’s share on this interpretation with inclusion of both, ignoring other heirs’ claims on the held share.
-/
namespace Talmud.RansomAfterDeath
open Catalog

def test (v w : Person) (i : Prop) (h r t : Nat) := v=«rabbi-shimon-b-lakish» ∧ w=«rabbi-akiva» ∧ (i ∧ t=h+r ∨ ¬i ∧ t=h)

theorem criterion (h r a b : Nat) (q : test «rabbi-shimon-b-lakish» «rabbi-akiva» False h r a) (s : test «rabbi-shimon-b-lakish» «rabbi-akiva» True h r b) :
    a≤b ∧ b-a=r := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

theorem boundary (h r t : Nat) :
    test «rabbi-shimon-b-lakish» «rabbi-akiva» True h r t ∧ test «rabbi-shimon-b-lakish» «rabbi-akiva» False h r t ↔ r=0 ∧ t=h := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

end Talmud.RansomAfterDeath
