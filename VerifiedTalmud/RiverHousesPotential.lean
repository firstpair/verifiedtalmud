import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RiverHousesPotential
open Catalog
set_option autoImplicit false

def revision (p : Person) (w v u : Prop) := p=«abaye» ∧ ((v ↔ w) ∧ (u → v))

def attribution7 : List String := ["הנהו", "בני", "קקונאי", "דאתי", "לקמיה", "דרב", "יוסף", "אמרו", "ליה", "הב", "לן", "גברא", "דליערב", "לן", "מאתין", "א\"ל", "לאביי", "זיל", "ערב", "להו", "וחזי", "דלא", "מצווח'", "עלה", "בבי", "מדרשא", "אזל", "חזא", "להנהו", "בתי", "דפתיחי", "לנהרא", "אמר", "הני", "להוי", "שיור", "למתא"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution7.drop 5).take 2 = ["דרב", "יוסף"]) else
  false

theorem blocked (w v u : Prop) (h : revision «abaye» w v u) (k : ¬w) : (participant «rav-yosef-b-chiyya» = true) ∧
    (¬v ∧ ¬u) := by
  refine ⟨by decide, ?_⟩
  unfold revision at *
  grind

theorem distinction (u : Prop) : (participant «rav-yosef-b-chiyya» = true) ∧
    (revision «abaye» True True u ∧ ¬revision «abaye» False False True) := by
  refine ⟨by decide, ?_⟩
  unfold revision at *
  grind

end Talmud.RiverHousesPotential
