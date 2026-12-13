import VerifiedTalmud.Catalog

namespace Talmud.LateWitnessChallenge
open Catalog

/- SOURCE: Jerusalem Talmud Rosh Hashanah 3:1:7.
MODELING: Model only Yehuda bar Pazi's case of discrediting witnesses after sanctification. A review is taken at or after discovery. The contrary automatic-reversal test is hypothetical. -/

def finality (p : Person) (declared : Nat) (disproved : Nat) (review : Nat) (valid : Prop) := p=«rabbi-yehudah-b-pazi» ∧ (declared<disproved ∧ disproved≤review → valid)

def reversal (disproved : Nat) (review : Nat) (valid : Prop) := disproved≤review → ¬valid

theorem noAutomaticReversal (declared : Nat) (disproved : Nat) (review : Nat) (valid : Prop) : finality «rabbi-yehudah-b-pazi» declared disproved review valid → reversal disproved review valid → declared<disproved → review<disproved := by
  unfold finality reversal at *
  grind

theorem boundaryOfSilence (declared : Nat) (disproved : Nat) (review : Nat) : declared=disproved → finality «rabbi-yehudah-b-pazi» declared disproved review True ∧ finality «rabbi-yehudah-b-pazi» declared disproved review False := by
  unfold finality at *
  grind

end Talmud.LateWitnessChallenge
