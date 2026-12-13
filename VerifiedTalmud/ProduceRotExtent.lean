import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 98b:14. Rav Pappa reconciles payment at original value with return in kind by the extent of decay.
MODEL: Use a positive affected count and two possible results, with full decay requiring original-value payment.
-/
namespace Talmud.ProduceRotExtent
open Catalog

def test (v : Person) (p : Prop) (n t : Nat) := v=«rav-pappa» ∧ (0<n ∧ n≤t ∧ (p ↔ n=t))

theorem criterion (n t : Nat) (_q : test «rav-pappa» False n t) :
    test «rav-pappa» True (n+1) t ↔ n+1=t := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) (n t : Nat) (_q : test «rav-pappa» p n t) :
    test «rav-pappa» False n (t+1) ∧ test «rav-pappa» p (n+1) (t+1) := by
  simp [test] at * <;> grind

end Talmud.ProduceRotExtent
