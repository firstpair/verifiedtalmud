import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 5:3:4. Shimon ben Shetaḥ explains his contribution through release of half the nezirim while Yannai contributes animals.
MODEL: Use three offerings per remaining nazir and count avoided obligations separately from funded offerings.
-/
namespace Talmud.NaziriteContributionBalance
open Catalog

def test (v : Person) (n r a : Nat) := r≤n ∧ ((v=«shimon-b-shetach» ∧ a=3*r) ∨ (v=«yannai» ∧ a=3*(n-r)))

theorem criterion (n r x y : Nat) (h : test «shimon-b-shetach» n r x) (k : test «yannai» n r y) :
    x+y=3*n ∧ (x=y ↔ n=2*r) := by
  simp [test,«shimon-b-shetach»,«yannai»] at * <;> grind

theorem boundary (r x y : Nat) (h : test «shimon-b-shetach» 300 r x) (k : test «yannai» 300 r y) (q : y=450) :
    r=150 ∧ x=450 ∧ x+y=900 := by
  simp [test,«shimon-b-shetach»,«yannai»] at * <;> grind

end Talmud.NaziriteContributionBalance
