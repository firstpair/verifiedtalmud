import VerifiedTalmud.Catalog
/-! 1:5:3. Classify the two directions of marriage between priestly and other Israelite families. The final opinion addresses both. -/
namespace Talmud.MarriageDirections
open Catalog

def penalty (p : Person) (bride groom : Bool) :=
  p = «rebbi-yose-b-rebbu-abun» ∧ ((bride = true ∧ groom = false) ∨ (bride = false ∧ groom = true))
theorem both (b g : Bool) : penalty «rebbi-yose-b-rebbu-abun» b g ↔ b ≠ g := by
  cases b <;> cases g <;> simp [penalty]
theorem reverse (b g : Bool) : penalty «rebbi-yose-b-rebbu-abun» b g ↔ penalty «rebbi-yose-b-rebbu-abun» g b := by
  rw [both,both]; exact ne_comm
theorem forced (b g : Bool) (h : penalty «rebbi-yose-b-rebbu-abun» b g) : g = !b := by
  cases b <;> cases g <;> simp_all [penalty]

end Talmud.MarriageDirections
