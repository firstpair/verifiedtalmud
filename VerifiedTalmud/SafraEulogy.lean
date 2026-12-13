import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 25a:7-8. Abaye distinguishes honor for a scholar from honor limited to an individual’s teacher after Rav Safra’s death.
MODEL: Model the two proposed qualifications during a continuing eulogy. Earlier study and circulation of teachings are distinct from the scholar criterion.
-/
namespace Talmud.SafraEulogy
open Catalog

def owes (view subject : Person) (pupil during : Prop) :=
  subject=«rav-safra» ∧ during ∧ (view=«abaye» ∨ pupil)

theorem counter (p e : Prop) :
    owes «abaye» «rav-safra» p e ∧ ¬(p ∧ e) ↔ e ∧ ¬p := by
  simp [owes] <;> grind

theorem timing (e : Prop) :
    (∀ p, owes «abaye» «rav-safra» p e) ↔ e := by
  simp [owes]

end Talmud.SafraEulogy
