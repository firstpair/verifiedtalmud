import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HalterEvidence
open Catalog

/- SOURCE: Shabbat 52a:10–11.
MODELING: Compare Yosef's explicit wrapped halters on Huna's calves with the open question about Rabbi's mules. Treat wrapped and led as the proposed alternatives. -/

def report (p : Person) (calves : Prop) := p=«rav-yosef-b-chiyya» ∧ calves

def question (p : Person) (mules : Prop) (led : Prop) := p=rabi ∧ (mules ↔ ¬led)

def transfer (calves : Prop) (mules : Prop) := calves → mules

def attribution10 : List String := ["במתניתא", "תנא", "יוצאין", "כרוכין", "לימשך", "אמר", "רב", "יוסף", "חזינא", "להו", "לעיגלי", "דבי", "רב", "הונא", "יוצאין", "באפסריהן", "כרוכין", "בשבת"]
def attribution11 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "ר'", "חנינא", "מולאות", "של", "בית", "רבי", "יוצאות", "באפסריהן", "בשבת", "איבעיא", "להו", "כרוכין", "או", "נמשכין"]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution10.drop 12).take 2 = ["רב", "הונא"]) else
  if p = «rav-dimi» then decide ((attribution11.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution11.drop 6).take 1 = ["חנינא"]) else
  false

theorem missingBridge (calves : Prop) (mules : Prop) (led : Prop) : (participant «rav-huna» = true ∧
     participant «rav-dimi» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (report «rav-yosef-b-chiyya» calves → question rabi mules led → (transfer calves mules ↔ ¬led)) := by
  refine ⟨by decide, ?_⟩
  unfold report question transfer at *
  grind

theorem observationLeavesBothOpen (calves : Prop) : (participant «rav-huna» = true ∧
     participant «rav-dimi» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (report «rav-yosef-b-chiyya» calves → question rabi True False ∧ question rabi False True ∧ transfer calves True ∧ ¬transfer calves False) := by
  refine ⟨by decide, ?_⟩
  unfold report question transfer at *
  grind

end Talmud.HalterEvidence
