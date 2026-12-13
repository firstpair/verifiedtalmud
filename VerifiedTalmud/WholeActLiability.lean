import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 72a:5-6. Rav Ashi objects that full liability requires the whole act to concern the owner’s property.
MODEL: Represent the initial qualifying part and subsequent disqualified part by additive lengths. The rival suggestion uses just the first positive portion.
-/
namespace Talmud.WholeActLiability
open Catalog

def test (v : Person) (p q : Nat) := v=«rav-ashi» ∧ (0<p ∧ p=p+q)

theorem criterion (p q : Nat) :
    0<p ∧ ¬test «rav-ashi» p q ↔ 0<p ∧ 0<q := by
  simp [test] at * <;> grind

theorem boundary (p q r : Nat) (h : 0<p) (k : r≤q) :
    test «rav-ashi» (p+r) (q-r) ↔ r=q := by
  simp [test] at * <;> grind

end Talmud.WholeActLiability
