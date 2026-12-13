import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 3:5:3. Rabbi Yohanan attributes the shearings rule to Rabbi Yehuda, supporting reservation against the standing-grain theory.
MODEL: Compare seller responsibility under a retained share against an explanation requiring standing grain. Let the retained share be the unsold part of an integral total.
-/
namespace Talmud.ShearingsCounterexample
open Catalog

def test (v w : Person) (g : Prop) (n s : Nat) := v=«rabbi-yehudah-b-ilai» ∧ w=«rabbi-yochanan-b-napacha» ∧ (s≤n ∧ s<n ∧ ¬(s<n ∧ g))

theorem criterion (g : Prop) (n s : Nat) :
    test «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» g n s ↔ s<n ∧ ¬g := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (g : Prop) (n s k : Nat) (h : test «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» g n s) :
    test «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» g n (s+k) ↔ k<n-s := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ShearingsCounterexample
