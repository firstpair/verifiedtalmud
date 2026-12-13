import VerifiedTalmud.Catalog
/-! 146a:2. NARRATIVE A comparison within Rabbi Abba bar Kahana’s account. These are examples named here, not a complete genealogy. -/
namespace Talmud.ThreeGenerations
open Catalog

abbrev exampleOf (p q : Person) := (p = «abraham» ∧ q = «ishmael») ∨ (p = «isaac» ∧ q = «esau»)
def generation (s p : Person) :=
  s = «rebbi-abba-b-kahana» ∧ (p = «abraham» ∨ p = «isaac» ∨ p = «jacob»)

theorem third (p : Person) (h : generation «rebbi-abba-b-kahana» p) :
    (¬ ∃ q, exampleOf p q) ↔ p = «jacob» := by
  rcases h.2 with rfl|rfl|rfl <;> simp [exampleOf,show «jacob» ≠ «abraham» by decide,show «jacob» ≠ «isaac» by decide] <;> decide

theorem identify (p q : Person) (h : exampleOf p q) :
    (p = «abraham» ↔ q = «ishmael») ∧ (p = «isaac» ↔ q = «esau») := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

end Talmud.ThreeGenerations
