import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 126b:15-17. Rav Ḥisda distinguishes four of five from five in a large store.
MODEL: Restrict to opened stores of at least five baskets and take larger as more than five, following the first wording.
-/
namespace Talmud.BasketResidual
open Catalog

def test (v : Person) (stock moved : Nat) := v=«rav-chisda» ∧ moved≤5 ∧ moved<stock

theorem distinction (s : Nat) (h : 5≤s) :
    (test «rav-chisda» s 4 ∧ ¬test «rav-chisda» s 5) ↔ s=5 := by
  simp [test] at * <;> omega

theorem tight (s m : Nat) (h : test «rav-chisda» s m) :
    ¬test «rav-chisda» s (m+1) ↔ m=5 ∨ s=m+1 := by
  simp [test] at * <;> omega

end Talmud.BasketResidual
