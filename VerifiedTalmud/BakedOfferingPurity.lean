import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 63b:3-4. Rabbi Yose son of Rabbi Yehuda treats loaves and wafers as distinct kinds for the single baked offering.
MODEL: Model a fixed positive quantity in uniform units. The translation applies the distinction to any mixture, including the proposed half-and-half case.
-/
namespace Talmud.BakedOfferingPurity
open Catalog

def test (v : Person) (n l x : Nat) := v=«rabbi-yose-b-yehudah» ∧ (0<n ∧ l+x=n ∧ (l=0 ∨ x=0))

theorem criterion (n l x : Nat) (h : test «rabbi-yose-b-yehudah» n l x) :
    (l=n ↔ x=0) ∧ l≠x := by
  simp [test] at * <;> grind

theorem boundary (n l x k : Nat) (h : test «rabbi-yose-b-yehudah» n l x) (q : k≤l) :
    test «rabbi-yose-b-yehudah» n (l-k) (x+k) ↔ k=0 ∨ k=n := by
  simp [test] at * <;> grind

end Talmud.BakedOfferingPurity
