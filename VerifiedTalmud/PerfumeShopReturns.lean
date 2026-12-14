import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 53a:28-30. Rav Huna’s nonfragrance exclusion is challenged by the perfume shop, explained by its intention to attract buyers.
MODEL: Count blessings for entries with fragrance perceived, assuming a scent purpose even alongside sale. Duration and exits without reentry add nothing.
-/
namespace Talmud.PerfumeShopReturns
open Catalog

def test (v : Person) (s : Prop) (e b : Nat) := v=«rav-huna» ∧ ((s ∧ b=e ∨ ¬s ∧ b=0))

theorem criterion (e b : Nat) :
    test «rav-huna» True e b ∧ test «rav-huna» False e b ↔ e=0 ∧ b=0 := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) (e b : Nat) (q : test «rav-huna» s e b) :
    test «rav-huna» s (e+1) (b+1) ↔ s := by
  simp [test] at * <;> grind

end Talmud.PerfumeShopReturns
