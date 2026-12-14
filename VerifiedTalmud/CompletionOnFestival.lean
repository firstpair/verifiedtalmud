import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 18b:12. Mar Zutra reports Rav Huna’s ruling to complete the fast.
MODEL: Assume an applicable communal fast already begun. Use nightfall as the target and take a proposed release time plus any extension. Leave the parenthetical attribution of the rival view unresolved.
-/
namespace Talmud.CompletionOnFestival
open Catalog

def test (v w : Person) (n e x : Nat) := v=«mar-zutra» ∧ w=«rav-huna» ∧ (e+x≥n)

theorem criterion (n e x : Nat) :
    test «mar-zutra» «rav-huna» n e x ↔ n-e≤x := by
  simp [test,«mar-zutra»,«rav-huna»] at * <;> grind

theorem boundary (n e a x : Nat) (h : e≤n) (q : a≤n-e) :
    (test «mar-zutra» «rav-huna» n (e+a) x ↔ n-e-a≤x) ∧ (n-(e+a))+a=n-e := by
  simp [test,«mar-zutra»,«rav-huna»] at * <;> grind

end Talmud.CompletionOnFestival
