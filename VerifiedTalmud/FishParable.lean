import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 61b:7. Akiva answers Pappos by comparing danger in the river with loss of a necessary condition on land.
MODEL: Staying in water is necessary but may not suffice. Treat survival as a possibility in a set of circumstances.
-/
namespace Talmud.FishParable
open Catalog

def possible (teacher : Person) (water escape : Prop) :=
  teacher = «rabbi-akiva» ∧ water ∧ escape

theorem dominance (circumstance : Nat → Prop) :
    (∃ i, possible «rabbi-akiva» True (circumstance i) ∧
     ¬ possible «rabbi-akiva» False True) ↔ ∃ i, circumstance i := by
  simp [possible]

def jailed (p : Person) := p = «rabbi-akiva» ∨ p = «pappos-b-yehudah»

theorem sameOutcome :
    ¬ ∃ motive : Person → Prop, motive «rabbi-akiva» ∧ ¬ motive «pappos-b-yehudah» ∧
      ∀ a b, (jailed a ↔ jailed b) → (motive a ↔ motive b) := by
  rintro ⟨m,ha,hp,determined⟩
  exact hp ((determined _ _ (by simp [jailed])).mp ha)

end Talmud.FishParable
