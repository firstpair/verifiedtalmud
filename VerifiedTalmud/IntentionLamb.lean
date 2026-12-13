import VerifiedTalmud.Catalog

namespace Talmud.IntentionLamb
open Catalog
set_option autoImplicit false

/- First coordinate is the intention to transgress, second the outcome. -/
def argument (p : Person) (A : Bool → Bool → Prop) :=
  p = «rabbi-akiva» ∧ A true false ∧ (A true false → A true true)

theorem outcome_independent (A : Bool → Bool → Prop) :
    argument «rabbi-akiva» A ↔ ∀ outcome, A true outcome := by
  constructor
  · intro h b
    cases b
    · exact h.2.1
    · exact h.2.2 h.2.1
  · exact fun h => ⟨rfl,h false,fun _ => h true⟩

theorem innocent_axis (P : Bool → Prop) :
    ∃ A, argument «rabbi-akiva» A ∧ ∀ b, A false b ↔ P b := by
  refine ⟨fun i b => i = true ∨ P b,?_⟩
  simp [argument]

theorem transfer_needed :
    ∃ A : Bool → Bool → Prop, A true false ∧ ¬A true true ∧
      ¬argument «rabbi-akiva» A := by
  refine ⟨fun _ b => b = false,?_⟩
  simp [argument]

end Talmud.IntentionLamb
