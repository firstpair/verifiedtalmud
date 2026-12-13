import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 4:2:7. Reish Lakish distinguishes purchases from one’s neighbor from the other case with respect to taking possession.
MODEL: Track satisfaction of this requirement alone. Among n purchases from a neighbor and m others, let x and y count those with possession in each group. Assume all counts within their groups. The stricter comparison requires possession in both.
-/
namespace Talmud.NeighborPossessionRequirement
open Catalog

def test (v : Person) (u : Prop) (n m x y : Nat) := v=«rabbi-shimon-b-lakish» ∧ (x≤n ∧ y≤m ∧ n≤x ∧ (u → n+m≤x+y))

theorem criterion (n m x y : Nat) :
    test «rabbi-shimon-b-lakish» False n m x y ∧ ¬test «rabbi-shimon-b-lakish» True n m x y ↔ x=n ∧ y<m := by
  simp [test] at * <;> grind

theorem boundary (n m x y k : Nat) (h : test «rabbi-shimon-b-lakish» False n m x y) :
    test «rabbi-shimon-b-lakish» True n m x (y+k) ↔ k=m-y := by
  simp [test] at * <;> omega

end Talmud.NeighborPossessionRequirement
