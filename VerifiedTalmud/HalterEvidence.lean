import VerifiedTalmud.Catalog

namespace Talmud.HalterEvidence
open Catalog

/- SOURCE: Shabbat 52a:10–11.
MODELING: Compare Yosef's explicit wrapped halters on Huna's calves with the open question about Rabbi's mules. Treat wrapped and led as the proposed alternatives. -/

def report (p : Person) (calves : Prop) := p=«rav-yosef-b-chiyya» ∧ calves

def question (p : Person) (mules : Prop) (led : Prop) := p=rabi ∧ (mules ↔ ¬led)

def transfer (calves : Prop) (mules : Prop) := calves → mules

theorem missingBridge (calves : Prop) (mules : Prop) (led : Prop) : report «rav-yosef-b-chiyya» calves → question rabi mules led → (transfer calves mules ↔ ¬led) := by
  unfold report question transfer at *
  grind

theorem observationLeavesBothOpen (calves : Prop) : report «rav-yosef-b-chiyya» calves → question rabi True False ∧ question rabi False True ∧ transfer calves True ∧ ¬transfer calves False := by
  unfold report question transfer at *
  grind

end Talmud.HalterEvidence
