import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 103b:15-17. Rabbi Hiyya’s visit to Rabbi is reconciled with nonappointment by exchanging the roles or avoiding disruption of good deeds.
MODEL: Compare explanatory routes without attributing either resolution to the participants.
-/
namespace Talmud.IllnessNarrativeOptions
open Catalog

def test (v w : Person) (r d a : Prop) := v=«rabbi-chiyya» ∧ w=«rabi» ∧ (r ∨ d ∧ a)

theorem criterion (d a : Prop) :
    test «rabbi-chiyya» «rabi» True d a ∧ ¬test «rabbi-chiyya» «rabi» False d a ↔ ¬d ∨ ¬a := by
  simp [test,«rabbi-chiyya»,«rabi»] at * <;> grind

theorem boundary (r d a : Prop) :
    test «rabbi-chiyya» «rabi» r d False ∧ test «rabbi-chiyya» «rabi» r False a ↔ r := by
  simp [test,«rabbi-chiyya»,«rabi»] at * <;> grind

end Talmud.IllnessNarrativeOptions
