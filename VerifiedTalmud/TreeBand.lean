import VerifiedTalmud.Catalog

namespace Talmud.TreeBand
open Catalog
set_option autoImplicit false

def acquired (p : Person) (trees tripod : Prop) :=
  trees ∧ (tripod ∨ p = «rav»)

theorem dispute (t d : Prop) :
    acquired «rav» t d ∧ ¬acquired «shmuel-(amora)» t d ↔ t ∧ ¬d := by
  simp [acquired,show «shmuel-(amora)» ≠ «rav» by decide]
  grind

theorem obstacle :
    ¬∃ f : Prop → Prop, ∀ t : Prop,
      acquired «shmuel-(amora)» t True ↔ f True := by
  rintro ⟨f,a⟩
  have yes := a True
  have no := a False
  simp [acquired] at yes no
  exact no yes

end Talmud.TreeBand
