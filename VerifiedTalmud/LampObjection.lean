import VerifiedTalmud.Catalog

namespace Talmud.LampObjection
open Catalog
set_option autoImplicit false

inductive Reply where | otherRoom | partition | vessel | refusal

def answer (room screen pot : Bool) : Reply :=
  if room then .otherRoom else if screen then .partition else if pot then .vessel else .refusal

def dialogue (asker teacher : Person) (r s v : Bool) (result : Reply) :=
  asker = «abba-b-marta» ∧ teacher = «abaye» ∧ result = answer r s v

theorem terminal (r s v : Bool) :
    dialogue «abba-b-marta» «abaye» r s v .refusal ↔ r = false ∧ s = false ∧ v = false := by
  cases r <;> cases s <;> cases v <;> simp [dialogue,answer]

theorem last_option (r s v : Bool) :
    dialogue «abba-b-marta» «abaye» r s v .vessel ↔ r = false ∧ s = false ∧ v = true := by
  cases r <;> cases s <;> cases v <;> simp [dialogue,answer]

theorem same_availability :
    ¬∃ f : Bool → Reply, ∀ r s v, dialogue «abba-b-marta» «abaye» r s v (f (r || s || v)) := by
  rintro ⟨f,h⟩
  have a := (h true false false).2.2
  have b := (h false false true).2.2
  simp [answer] at a b
  grind

end Talmud.LampObjection
