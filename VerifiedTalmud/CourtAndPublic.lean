import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CourtAndPublic
open Catalog

/- SOURCE: Sanhedrin 8a:6.
MODELING: Use Simlai's paired instructions as criteria for these two duties alone. Do not choose between the attributions of the following extent gloss. -/

def paired (p : Person) (respect : Prop) (patient : Prop) (publicOK : Prop) (judgeOK : Prop) := p=«rabbi-simlai» ∧ (publicOK ↔ respect) ∧ (judgeOK ↔ patient)

def attribution6 : List String := ["כתיב", "(דברים", "א,", "טז)", "ואצוה", "את", "שופטיכם", "בעת", "ההיא", "וכתיב", "(דברים", "א,", "יח)", "ואצוה", "אתכם", "בעת", "ההיא", "אמר", "רבי", "אלעזר", "אמר", "רבי", "שמלאי", "אזהרה", "לציבור", "שתהא", "אימת", "דיין", "עליהן", "ואזהרה", "לדיין", "שיסבול", "את", "הציבור", "עד", "כמה", "אמר", "רבי", "חנן", "ואיתימא", "רבי", "שבתאי", "(במדבר", "יא,", "יב)", "כאשר", "ישא", "האומן", "את", "היונק"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution6.drop 18).take 2 = ["רבי", "אלעזר"]) else
  if p = «rebbi-hanan» then decide ((attribution6.drop 37).take 2 = ["רבי", "חנן"]) else
  if p = «rabbi-shabbetai» then decide ((attribution6.drop 40).take 2 = ["רבי", "שבתאי"]) else
  false

theorem oneFailure (respect : Prop) (patient : Prop) (publicOK : Prop) (judgeOK : Prop) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rebbi-hanan» = true ∧
     participant «rabbi-shabbetai» = true) ∧
    (paired «rabbi-simlai» respect patient publicOK judgeOK → (¬(publicOK ↔ judgeOK) ↔ ¬(respect ↔ patient))) := by
  refine ⟨by decide, ?_⟩
  unfold paired at *
  grind

theorem asymmetricExample (respect : Prop) (patient : Prop) (publicOK : Prop) (judgeOK : Prop) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rebbi-hanan» = true ∧
     participant «rabbi-shabbetai» = true) ∧
    (paired «rabbi-simlai» respect patient publicOK judgeOK → respect → ¬patient → publicOK ∧ ¬(publicOK → judgeOK)) := by
  refine ⟨by decide, ?_⟩
  unfold paired at *
  grind

end Talmud.CourtAndPublic
