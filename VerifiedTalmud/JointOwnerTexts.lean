import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 93a:7-8. Rabbi Yehuda needs a text for the heir. The Gemara offers two allocations of the three occurrences.
MODEL: Count two basic exclusions together or separately and optionally include all joint owners.
-/
namespace Talmud.JointOwnerTexts
open Catalog

def test (v : Person) (base joint : Nat) := v=«rabbi-yehudah-b-ilai» ∧ 1≤base ∧ base≤2 ∧ joint≤1 ∧ base+joint+1=3

theorem forced (b j : Nat) :
    test «rabbi-yehudah-b-ilai» b j ↔ (b=1 ∧ j=1) ∨ (b=2 ∧ j=0) := by
  simp [test] at * <;> omega

theorem change (a b x y : Nat) (h : test «rabbi-yehudah-b-ilai» a x) (k : test «rabbi-yehudah-b-ilai» b y) :
    (x<y ↔ b<a) ∧ x+a=y+b := by
  simp [test] at * <;> omega

end Talmud.JointOwnerTexts
