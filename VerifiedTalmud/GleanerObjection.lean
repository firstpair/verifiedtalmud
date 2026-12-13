import VerifiedTalmud.Catalog
/-! 9:1:1. SOURCE Tarfon restricts collection to poor priests. Akiva tests the risk rationale by asking about purity. MODELING his challenge as an added condition, not a ruling in his name. -/
namespace Talmud.GleanerObjection
open Catalog

def filterBy (speaker : Person) (priest pure : Prop) := priest ∧ (speaker = «rabbi-akiva» → pure)

theorem challenge (p q : Prop) : filterBy «rabbi-tarfon» p q ∧ ¬ filterBy «rabbi-akiva» p q ↔ p ∧ ¬ q := by
  have h : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  simp [filterBy,h]
  grind

theorem onlyIf (group : Nat → Prop) (clean : Nat → Prop) :
    (∀ i, filterBy «rabbi-tarfon» (group i) (clean i) → filterBy «rabbi-akiva» (group i) (clean i)) ↔
    ∀ i, group i → clean i := by
  have n : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  simp [filterBy,n]
  exact ⟨fun h i k => (h i k).2, fun h i k => ⟨k,h i k⟩⟩

end Talmud.GleanerObjection
