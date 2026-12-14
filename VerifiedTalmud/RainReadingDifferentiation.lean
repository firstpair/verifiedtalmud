import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 8b:5-6. Rabbi Shmuel bar Nahmani’s geographic rain reading pairs earth with mercy, while the alternative distinguishes seed from storage.
MODEL: Compare whether two clauses share an outcome. Treat correction, earth and mercy as mutually exclusive clause labels represented by two flags, correction first.
-/
namespace Talmud.RainReadingDifferentiation
open Catalog

def test (v : Person) (g c e x y : Prop) := v=«rabbi-shmuel-b-nahmani» ∧ (((c ↔ x) ∧ (c ∨ g ∨ (e ↔ y))))

theorem criterion (c e x y : Prop) :
    test «rabbi-shmuel-b-nahmani» True c e x y ∧ ¬test «rabbi-shmuel-b-nahmani» False c e x y ↔ ¬c ∧ ¬x ∧ ¬(e ↔ y) := by
  simp [test] at * <;> grind

theorem boundary (c e x y : Prop) (q : test «rabbi-shmuel-b-nahmani» False c e x y) :
    test «rabbi-shmuel-b-nahmani» True c e x y ∧ (test «rabbi-shmuel-b-nahmani» False c e False True ↔ test «rabbi-shmuel-b-nahmani» False x y False True) := by
  simp [test] at * <;> grind

end Talmud.RainReadingDifferentiation
