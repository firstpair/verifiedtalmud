import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 9:6:3. The report in Rabbi Yishmael’s name contrasts one count with several and asks about simultaneous onset.
MODEL: Encode the one and two counts of the two stated examples. Compare two extensions to the unassigned case without choosing between them.
-/
namespace Talmud.SimultaneousCountsOpen
open Catalog

def test (v : Person) (a b : Prop) (n : Nat) := v=«rabbi-yishmael-b-elisha» ∧ (¬(a ∧ b) ∧ (a → n=1) ∧ (b → n=2) ∧ 1≤n ∧ n≤2)

theorem criterion (a b : Prop) :
    test «rabbi-yishmael-b-elisha» a b 1 ∧ test «rabbi-yishmael-b-elisha» a b 2 ↔ ¬a ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (x y : Nat) (h : test «rabbi-yishmael-b-elisha» a b x) (q : test «rabbi-yishmael-b-elisha» a b y) (k : x≠y) :
    x+y=3 ∧ ¬a ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.SimultaneousCountsOpen
