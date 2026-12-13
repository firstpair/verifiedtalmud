import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 9:4:3. Rabbi Ammi gives the Cappadocians a market alternative when they lack the friends required for the earlier declaration.
MODEL: Compare feasibility of the reported procedures only. Assume declaration and subsequent availability where needed. Model a quiet market and taking the goods there as independent conditions and count available friends.
-/
namespace Talmud.SepphorisMarketFallback
open Catalog

def test (v : Person) (q m : Prop) (n : Nat) := v=«rabbi-ammi» ∧ (q ∧ m ∧ n<3)

theorem criterion (q m : Prop) (n k : Nat) (h : test «rabbi-ammi» q m n) :
    test «rabbi-ammi» q m (n+k) ↔ k<3-n := by
  simp [test] at * <;> grind

theorem boundary (q m : Prop) (n : Nat) :
    (test «rabbi-ammi» q m n ∨ 3≤n) ↔ ((q ∨ 3≤n) ∧ (m ∨ 3≤n)) := by
  simp [test] at * <;> grind

end Talmud.SepphorisMarketFallback
