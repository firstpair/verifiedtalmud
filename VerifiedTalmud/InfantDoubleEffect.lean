import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 7:8:1-3. Bar Kappara says even a day-old child both enables and disables in the mishna’s family.
MODEL: Compare mother and maternal grandmother on the stated lineage alone, with day one the earliest counted day. Ignore other grounds.
-/
namespace Talmud.InfantDoubleEffect
open Catalog

def test (v : Person) (age : Nat) (mother grandmother : Prop) := v=«bar-kappara» ∧ (mother ↔ 1≤age) ∧ (grandmother ↔ age<1)

theorem criterion (a : Nat) (m g : Prop) (h : test «bar-kappara» a m g) :
    (m ∨ g) ∧ ¬(m ∧ g) := by
  simp [test] at * <;> grind

theorem boundary (a k : Nat) (m g : Prop) (h : test «bar-kappara» a m g) :
    test «bar-kappara» (a+k) m g ↔ 0<a ∨ k=0 := by
  simp [test] at * <;> grind

end Talmud.InfantDoubleEffect
