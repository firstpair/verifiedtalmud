import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.YouthAndFirstMarriage
open Catalog

/- SOURCE: Sanhedrin 22a:22.
MODELING: Compare Shmuel bar Nahman's exception with Yehuda's reported necessary condition for comfort. Test separately the premise that the first wife was the wife of youth. -/

def irreplaceable (p : Person) (youth : Prop) (replaceable : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (youth → ¬replaceable)

def necessary (p : Person) (first : Prop) (comfort : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (comfort → first)

def attribution22 : List String := ["א\"ר", "שמואל", "בר", "נחמן", "לכל", "יש", "תמורה", "חוץ", "מאשת", "נעורים", "שנא'", "(ישעיהו", "נד,", "ו)", "ואשת", "נעורים", "כי", "תמאס", "מתני", "לה", "רב", "יהודה", "לרב", "יצחק", "בריה", "אין", "אדם", "מוצא", "קורת", "רוח", "אלא", "מאשתו", "ראשונה", "שנא'", "(משלי", "ה,", "יח)", "יהי", "מקורך", "ברוך", "ושמח", "מאשת"]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution22.drop 11).take 1 = ["(ישעיהו"]) else
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((attribution22.drop 22).take 3 = ["לרב", "יצחק", "בריה"]) else
  false

theorem withIdentification (youth : Prop) (first : Prop) (replaceable : Prop) (comfort : Prop) : (participant «isaiah» = true ∧
     participant «rav-yitzhak-b-rav-yehudah» = true) ∧
    (irreplaceable «rabbi-shmuel-b-nahmani» youth replaceable → necessary «rav-yehudah-b-yechezkel» first comfort → (first → youth) → comfort → ¬replaceable) := by
  refine ⟨by decide, ?_⟩
  unfold irreplaceable necessary at *
  grind

theorem withoutIdentification (youth : Prop) (first : Prop) (replaceable : Prop) (comfort : Prop) : (participant «isaiah» = true ∧
     participant «rav-yitzhak-b-rav-yehudah» = true) ∧
    (irreplaceable «rabbi-shmuel-b-nahmani» youth replaceable → necessary «rav-yehudah-b-yechezkel» first comfort → comfort → replaceable → first ∧ ¬youth) := by
  refine ⟨by decide, ?_⟩
  unfold irreplaceable necessary at *
  grind

end Talmud.YouthAndFirstMarriage
