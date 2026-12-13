import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 15b:19. Rabbi Shimon reports a question about leftovers from five offerings in one lapse of awareness.
MODEL: Compare one liability per lapse with one per offering. Generalize the two counting functions to nonempty disjoint groups within one lapse and test the reported five. Do not choose between the live alternatives.
-/
namespace Talmud.FiveOfferingLapse
open Catalog

def test (v : Person) (b : Prop) (n x : Nat) := v=«shimon-bar-yochai» ∧ (0<n ∧ ((b ∧ x=n) ∨ (¬b ∧ x=1)))

theorem criterion (b : Prop) (n x y : Nat) (q : test «shimon-bar-yochai» b n x) (r : test «shimon-bar-yochai» b 5 y) :
    (x=1 ∧ y=1) ∨ (x=n ∧ y=5) := by
  simp [test] at * <;> grind

theorem boundary (b : Prop) (n m x y z : Nat) (p : test «shimon-bar-yochai» b n x) (q : test «shimon-bar-yochai» b m y) (r : test «shimon-bar-yochai» b (n+m) z) :
    (x+y=z ↔ b) ∧ (¬b → x+y=z+1) := by
  simp [test] at * <;> grind

end Talmud.FiveOfferingLapse
