import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 31a:13. Rabbi Yose the Galilean contrasts a garden yielding each seed’s kind with formation into one kind.
MODEL: Count represented kinds for a nonempty collection in the homily. No biological theory or factual prediction is assumed.
-/
namespace Talmud.SeedsAndKinds
open Catalog

def test (v : Person) (garden : Prop) (input output : Nat) := v=«rabbi-yose-hagelili» ∧ input>0 ∧ (garden → output=input) ∧ (¬garden → output=1)

theorem criterion (i o : Nat) :
    test «rabbi-yose-hagelili» True i o ∧ test «rabbi-yose-hagelili» False i o ↔ i=1 ∧ o=1 := by
  simp [test] at * <;> grind

theorem boundary (i a b : Nat) (h : test «rabbi-yose-hagelili» True i a) (k : test «rabbi-yose-hagelili» False i b) :
    b≤a ∧ (b<a ↔ 2≤i) := by
  simp [test] at * <;> grind

end Talmud.SeedsAndKinds
