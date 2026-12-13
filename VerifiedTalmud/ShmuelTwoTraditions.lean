import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 108b:10-11. Shmuel reports both rulings. The Gemara rejects assigning both to his father since Levi must account for one.
MODEL: Model the two-source premise as one report each. Preserve both possible assignments and infer no rule of practice.
-/
namespace Talmud.ShmuelTwoTraditions
open Catalog

def test (v : Person) (wine other : Person) := v=«shmuel-(amora)» ∧ (wine=«avuha-di-shmuel» ∨ wine=«levi-b-sisi») ∧ (other=«avuha-di-shmuel» ∨ other=«levi-b-sisi») ∧ wine≠other

theorem criterion (x y : Person) (_h : test «shmuel-(amora)» x y) :
    (x=«avuha-di-shmuel» ↔ y=«levi-b-sisi») ∧ (x=«levi-b-sisi» ↔ y=«avuha-di-shmuel») := by
  simp [test,«shmuel-(amora)»,«avuha-di-shmuel»,«levi-b-sisi»] at * <;> grind

theorem boundary (x y : Person) (_h : test «shmuel-(amora)» x y) :
    test «shmuel-(amora)» y x ∧ x≠y ∧ test «shmuel-(amora)» «avuha-di-shmuel» «levi-b-sisi» ∧ test «shmuel-(amora)» «levi-b-sisi» «avuha-di-shmuel» := by
  simp [test,«shmuel-(amora)»,«avuha-di-shmuel»,«levi-b-sisi»] at * <;> grind

end Talmud.ShmuelTwoTraditions
