import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:3:10. Rabbi Yohanan reports competing limits on the town declarations in the name of Rabbi Hoshaia.
MODEL: Compare just one with the spatial alternative for one or two towns, treating a single town as undispersed. Leave speakers unnamed.
-/
namespace Talmud.TownCountAndClustering
open Catalog

def test (v : Person) (c p : Prop) (n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ ((n=1 ∨ n=2 ∧ c ∧ p))

theorem criterion (p : Prop) (n : Nat) :
    test «rabbi-yochanan-b-napacha» True p n ∧ ¬test «rabbi-yochanan-b-napacha» False p n ↔ n=2 ∧ p := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) (m n : Nat) (h : test «rabbi-yochanan-b-napacha» c True n) (q : test «rabbi-yochanan-b-napacha» c False m) :
    n=m ∨ c ∧ n=m+1 := by
  simp [test] at * <;> grind

end Talmud.TownCountAndClustering
