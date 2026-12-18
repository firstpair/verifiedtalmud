import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 115a:8-10. Rava reads Nehemiah’s regional reference as explaining his absence rather than extending the witness rule to wartime.
MODEL: Compare scope of the two readings as evidence for accepting one witness. Silence under Rava’s reading does not decide wartime law.
-/
namespace Talmud.NehemiahRegionalEvidence
open Catalog

def test (v : Person) (reader : Person) (broad war : Prop) := v=«nechamiah-of-beit-deli» ∧ reader=«rava» ∧ (broad ∨ ¬war)

def attribution8 : List String := ["אמר", "רמי", "בר", "חמא", "ת\"ש", "אמר", "רבי", "עקיבא", "כשירדתי", "לנהרדעא", "לעבר", "השנה", "מצאתי", "נחמיה", "איש", "בית", "דלי", "ואמר", "לי", "שמעתי", "שאין", "משיאין", "את", "האשה", "בארץ", "ישראל", "על", "פי", "עד", "אחד", "אלא", "רבי", "יהודה", "בן", "בבא", "ונמתי", "לו", "כן", "הדברים", "אמר", "לי", "אמור", "להם", "משמי", "אתם", "יודעים", "המדינה", "הזו", "משובשת", "בגייסות", "כך", "מקובלני", "מר\"ג", "הזקן", "שמשיאין", "האשה", "על", "פי", "עד", "אחד"]

def participant (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((attribution8.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rabbi-akiva» then decide ((attribution8.drop 6).take 2 = ["רבי", "עקיבא"]) else
  if p = «rabbi-yehudah-b-bava» then decide ((attribution8.drop 31).take 4 = ["רבי", "יהודה", "בן", "בבא"]) else
  if p = «rabban-gamliel-hazaken-(i)» then decide ((attribution8.drop 52).take 2 = ["מר\"ג", "הזקן"]) else
  false

theorem criterion (w : Prop) :
    (participant «rami-b-hama» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-yehudah-b-bava» = true ∧
     participant «rabban-gamliel-hazaken-(i)» = true) ∧
    (test «nechamiah-of-beit-deli» «rava» True w ∧ ¬test «nechamiah-of-beit-deli» «rava» False w ↔ w) := by
  refine ⟨by decide, ?_⟩
  simp [test,«nechamiah-of-beit-deli»,«rava»] at * <;> grind

theorem boundary (b : Prop) :
    (participant «rami-b-hama» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-yehudah-b-bava» = true ∧
     participant «rabban-gamliel-hazaken-(i)» = true) ∧
    ((∀ w : Prop, test «nechamiah-of-beit-deli» «rava» b w) ↔ b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    simpa [test] using h True
  · intro h w
    simp [test,h]

end Talmud.NehemiahRegionalEvidence
