import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 32b:2-3. Samuel endorses the shape distinction. Abaye asks if the endorsement implies disagreement.
MODEL: Compare the endorsed permission with a possible dissent barring both shapes. Abaye is the questioner and is left outside the ruling.
-/
namespace Talmud.HideRulingScope
open Catalog

def test (v : Person) (elongated dissent : Prop) := v=«shmuel-(amora)» ∧ elongated ∧ ¬dissent

theorem criterion (e : Prop) :
    test «shmuel-(amora)» e False ∧ ¬test «shmuel-(amora)» e True ↔ e := by
  simp [test,«shmuel-(amora)»] at * <;> grind

theorem boundary (e d : Prop) :
    (test «shmuel-(amora)» e d ↔ test «shmuel-(amora)» e False) ↔ (d → ¬e) := by
  simp [test,«shmuel-(amora)»] at * <;> grind

end Talmud.HideRulingScope
