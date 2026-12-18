import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WitnessedPrivacy
open Catalog
set_option autoImplicit false

def objection (p : Person) (m w : Prop) := p=«shmuel-(amora)» ∧ (m ∧ ¬w)

def attribution10 : List String := ["אלא", "תנאי", "היא", "דתניא", "אמר", "רבי", "מאיר", "הזהרו", "בי", "מפני", "בתי", "אמר", "רבי", "טרפון", "הזהרו", "בי", "מפני", "כלתי", "ליגלג", "עליו", "אותו", "תלמיד", "אמר", "רבי", "אבהו", "משום", "רבי", "חנינא", "בן", "גמליאל", "לא", "היו", "ימים", "מועטים", "עד", "שנכשל", "אותו", "תלמיד", "בחמותו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution10.drop 5).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-tarfon» then decide ((attribution10.drop 12).take 2 = ["רבי", "טרפון"]) else
  if p = «rabbi-abahu» then decide ((attribution10.drop 23).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-hanina-b-gamliel» then decide ((attribution10.drop 26).take 4 = ["רבי", "חנינא", "בן", "גמליאל"]) else
  false

theorem test (m w : Prop) (h : objection «shmuel-(amora)» m w) : (participant «rabbi-meir» = true ∧
     participant «rabbi-tarfon» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-hanina-b-gamliel» = true) ∧
    (m ∧ ¬w ∧ ¬objection «shmuel-(amora)» m True ∧ ¬objection «shmuel-(amora)» False w) := by
  refine ⟨by decide, ?_⟩
  unfold objection at *
  grind

theorem contrast (m w : Prop) (h : objection «shmuel-(amora)» m w) (s : Prop) (a : s → w) : (participant «rabbi-meir» = true ∧
     participant «rabbi-tarfon» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-hanina-b-gamliel» = true) ∧
    (¬s ∧ m) := by
  refine ⟨by decide, ?_⟩
  unfold objection at *
  grind

end Talmud.WitnessedPrivacy
