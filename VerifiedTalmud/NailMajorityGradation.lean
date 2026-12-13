import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 94b:10. Rabbi Shimon ben Elazar’s teaching is reconstructed with three distinct legal outcomes.
MODEL: Assume the later qualifications about discomfort and direction. Classify from zero for permitted to one for exempt but forbidden and two for liability. Flags mark a detached majority, and use of an instrument.
-/
namespace Talmud.NailMajorityGradation
open Catalog

def test (v : Person) (m t : Prop) (x : Nat) := v=«rabbi-shimon-b-elazar» ∧ (((m ∧ ¬t ∧ x=0) ∨ (¬m ∧ t ∧ x=2) ∨ ((m ↔ t) ∧ x=1)))

theorem criterion (m t : Prop) (x y : Nat) (q : test «rabbi-shimon-b-elazar» m t x) (h : test «rabbi-shimon-b-elazar» (¬m) (¬t) y) :
    x+y=2 ∧ (x=y ↔ x=1) := by
  simp [test] at * <;> grind

theorem boundary (m : Prop) (x y : Nat) (q : test «rabbi-shimon-b-elazar» m False x) (h : test «rabbi-shimon-b-elazar» m True y) :
    y=x+1 := by
  simp [test] at * <;> grind

end Talmud.NailMajorityGradation
