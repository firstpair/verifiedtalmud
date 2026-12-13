import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 9b:1. The comparison transmitted in Rabbi Elazar’s name emphasizes accumulation of individual perutot.
MODEL: Compare an existing subtotal a and a later batch b with an arbitrary target n in perutot. The text supplies no fixed threshold.
-/
namespace Talmud.PerutaAccumulation
open Catalog

def test (v : Person) (a b n : Nat) := v=«rabbi-elazar-b-pedat» ∧ (n≤a+b)

theorem criterion (a b n : Nat) :
    (test «rabbi-elazar-b-pedat» a b n ∧ ¬test «rabbi-elazar-b-pedat» a 0 n) ↔ a<n ∧ n-a≤b := by
  simp [test] at * <;> grind

theorem boundary (a b n k : Nat) (q : test «rabbi-elazar-b-pedat» a b n) (h : k≤b) :
    test «rabbi-elazar-b-pedat» a (b-k) n ↔ k≤a+b-n := by
  simp [test] at * <;> grind

end Talmud.PerutaAccumulation
