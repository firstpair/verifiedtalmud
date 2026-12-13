import VerifiedTalmud.Catalog

namespace Talmud.SecurityInWine
open Catalog

/- SOURCE: Avodah Zarah 60b:3–6.
MODELING: Read Shmuel as requiring a claim on this wine. For Rav Ashi's comparison use inability to remove the wine before payment as evidence of security. Distinguish having any debt from this test. -/

def general (debt : Prop) := debt

def specific (p : Person) (debt : Prop) (secured : Prop) := p=«shmuel-(amora)» ∧ debt ∧ secured

def evidence (p : Person) (secured : Prop) (releaseBlocked : Prop) := p=«rav-ashi» ∧ (releaseBlocked → secured)

theorem unsecuredBalance (debt : Prop) (secured : Prop) : general debt ∧ ¬specific «shmuel-(amora)» debt secured ↔ debt ∧ ¬secured := by
  unfold general specific at *
  grind

theorem inferenceFromRefusal (debt : Prop) (secured : Prop) (releaseBlocked : Prop) : evidence «rav-ashi» secured releaseBlocked → releaseBlocked → (general debt ↔ specific «shmuel-(amora)» debt secured) ∧ evidence «rav-ashi» secured False := by
  unfold general specific evidence at *
  grind

end Talmud.SecurityInWine
