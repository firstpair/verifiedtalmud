import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 2:2:12. The house of Rabbi receives a mirror concession for government relations alongside a preexisting mirror rule.
MODEL: Within the two haircut contexts compare explicit mirror coverage with and without the family exception. This refers to the beneficiaries, not an opinion attributed to Rabbi. Mark the first setting g and the special household h.
-/
namespace Talmud.HouseholdMirrorException
open Catalog

def test (v : Person) (e g h : Prop) := v=«rabi» ∧ (g ∨ e ∧ h)

theorem criterion (g h : Prop) :
    test «rabi» True g h ∧ ¬test «rabi» False g h ↔ ¬g ∧ h := by
  simp [test] at * <;> grind

theorem boundary (e h : Prop) :
    (test «rabi» e True h ↔ test «rabi» e False h) ↔ e ∧ h := by
  simp [test] at * <;> grind

end Talmud.HouseholdMirrorException
