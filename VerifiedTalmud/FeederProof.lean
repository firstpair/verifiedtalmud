import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FeederProof
open Catalog
set_option autoImplicit false

def causes (p : Person) (s f w : Prop) := p=«abaye» ∧ ((w ↔ s ∨ f))

def attribution11 : List String := ["ת\"ש", "דתני", "דבי", "מנשה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אשה", "מדיחה", "את", "ידה", "אחת", "במים", "ונותנת", "פת", "לבנה", "קטן", "אמרו", "עליו", "על", "שמאי", "הזקן", "שלא", "רצה", "להאכיל", "בידו", "אחת", "וגזרו", "עליו", "שיאכיל", "בשתי", "ידיו"]

def participant (p : Person) : Bool :=
  if p = «menasheh-(amora)» then decide ((attribution11.drop 2).take 2 = ["דבי", "מנשה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution11.drop 4).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «shammai» then decide ((attribution11.drop 22).take 2 = ["שמאי", "הזקן"]) else
  false

theorem indeterminate (s : Prop) : (participant «menasheh-(amora)» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «shammai» = true) ∧
    ((causes «abaye» s False True ∧ causes «abaye» s True True) ↔ s) := by
  refine ⟨by decide, ?_⟩
  unfold causes at *
  grind

theorem test (s f w : Prop) (a : causes «abaye» s f w) (k : ¬s) : (participant «menasheh-(amora)» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «shammai» = true) ∧
    ((w ↔ f) ∧ (¬w ↔ ¬f)) := by
  refine ⟨by decide, ?_⟩
  unfold causes at *
  grind

end Talmud.FeederProof
