import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 7:10:1. Judah distinguishes boundary eruvin from courtyard eruvin. The discussion in 7:10:3 distinguishes intentional and accidental omission.
MODEL: Test consent and obstruction separately, without assuming that silence constitutes refusal.
-/
namespace Talmud.CourtyardConsent
open Catalog

def consentPass (v : Person) (courtyard agrees : Prop) :=
  agrees ∨ (v = «rabbi-yehudah-b-ilai» ∧ courtyard)

def obstructs (v : Person) (omitted deliberate : Prop) :=
  omitted ∧ (v = «rabbi-meir» ∨ deliberate)

theorem distinction (a : Prop) :
    (consentPass «rabbi-yehudah-b-ilai» True a ↔ consentPass «rabbi-yehudah-b-ilai» False a)
      ↔ a := by
  simp [consentPass]

theorem onlyAccident (o d : Prop) :
    (obstructs «rabbi-meir» o d ∧ ¬ obstructs «rabbi-yehudah-b-ilai» o d) ↔ o ∧ ¬ d := by
  simp [obstructs, «rabbi-meir», «rabbi-yehudah-b-ilai»]; grind

theorem omission (a : Prop) :
    consentPass «rabbi-yehudah-b-ilai» True a ∧ obstructs «rabbi-yehudah-b-ilai» True True := by
  simp [consentPass,obstructs]

end Talmud.CourtyardConsent
