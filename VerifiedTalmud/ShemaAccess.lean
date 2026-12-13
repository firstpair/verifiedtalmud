import VerifiedTalmud.Catalog

namespace Talmud.ShemaAccess
open Catalog
set_option autoImplicit false

/- Model a two-language opportunity set in Caesarea. Levi's attempted
   intervention removes the Greek option. It does not identify his motive. -/
def available (authority : Person) (hebrew : Prop) :=
  authority = «rabi» ∧ hebrew

def blocked (visitor : Person) (hebrew greek : Prop) :=
  visitor = «rabbi-levi-b-hayyata» ∧ (hebrew ∨ greek) ∧ ¬hebrew

theorem excluded (h g : Prop) :
    blocked «rabbi-levi-b-hayyata» h g ↔ g ∧ ¬available «rabi» h := by
  unfold available blocked
  grind

theorem greek_not_enough :
    ¬∃ f : Prop → Prop, ∀ h g, (blocked «rabbi-levi-b-hayyata» h g ↔ f g) := by
  rintro ⟨f,h⟩
  have a := h True True
  have b := h False True
  simp [blocked] at a b
  contradiction

theorem eligibility_gap (both greekOnly hebrewOnly : Nat) :
    (both + greekOnly + hebrewOnly) - (both + hebrewOnly) = greekOnly ∧
    (both + greekOnly + hebrewOnly = both + hebrewOnly ↔ greekOnly = 0) := by omega

end Talmud.ShemaAccess
