import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CrownTestimony
open Catalog

/- SOURCE: Avodah Zarah 44a:17.
MODELING: Rav’s paired conditional about candidates from David’s house. Model the testimony within the stated tradition, not a historical succession test. -/

def testimony (p : Person) (suitable : Prop) (fits : Prop) := p=rav ∧ (suitable → fits) ∧ (¬suitable → ¬fits)

def attribution17 : List String := ["(דברי", "הימים", "ב", "כג,", "יא)", "ויוציאו", "את", "בן", "המלך", "ויתנו", "עליו", "את", "הנזר", "ואת", "העדות", "נזר", "זו", "כלילא", "עדות", "א\"ר", "יהודה", "אמר", "רב", "עדות", "הוא", "לבית", "דוד", "שכל", "הראוי", "למלכות", "הולמתו", "וכל", "שאינו", "ראוי", "למלכות", "אין", "הולמתו"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution17.drop 19).take 2 = ["א\"ר", "יהודה"]) else
  if p = «king-david» then decide ((attribution17.drop 25).take 2 = ["לבית", "דוד"]) else
  false

theorem recoverSuitability (suitable : Prop) (fits : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «king-david» = true) ∧
    (testimony rav suitable fits → (fits ↔ suitable)) := by
  refine ⟨by decide, ?_⟩
  unfold testimony at *
  grind

theorem equalFit (suitable : Prop) (fits : Prop) (other : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «king-david» = true) ∧
    (testimony rav suitable fits → testimony rav other fits → (suitable ↔ other)) := by
  refine ⟨by decide, ?_⟩
  unfold testimony at *
  grind

end Talmud.CrownTestimony
