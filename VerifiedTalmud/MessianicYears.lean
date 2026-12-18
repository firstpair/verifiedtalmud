import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MessianicYears
open Catalog
set_option autoImplicit false

def future (p : Person) (y b : Prop) := p=«rav» ∧ (y ∧ (y → b))

def attribution12 : List String := ["אמר", "רב", "גידל", "אמר", "רב", "עתידין", "ישראל", "דאכלי", "שני", "משיח", "אמר", "רב", "יוסף", "פשיטא", "ואלא", "מאן", "אכיל", "להו", "חילק", "ובילק", "אכלי", "להו", "לאפוקי", "מדרבי", "הילל", "דאמר", "אין", "משיח", "לישראל", "שכבר", "אכלוהו", "בימי", "חזקיה"]

def participant (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((attribution12.drop 1).take 2 = ["רב", "גידל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((attribution12.drop 11).take 2 = ["רב", "יוסף"]) else
  if p = «rebbi-hillel» then decide ((attribution12.drop 23).take 2 = ["מדרבי", "הילל"]) else
  if p = «hezekiah» then decide ((attribution12.drop 31).take 2 = ["בימי", "חזקיה"]) else
  false

theorem gap (y b : Prop) : (participant «rav-giddel» = true ∧
     participant «rav-yosef-b-chiyya» = true ∧
     participant «rebbi-hillel» = true ∧
     participant «hezekiah» = true) ∧
    (((y → b) ∧ ¬future «rav» y b) ↔ ¬y) := by
  refine ⟨by decide, ?_⟩
  unfold future at *
  grind

theorem conflict (y b : Prop) (x : future «rav» y b) (h : Prop) (a : h → ¬y) : (participant «rav-giddel» = true ∧
     participant «rav-yosef-b-chiyya» = true ∧
     participant «rebbi-hillel» = true ∧
     participant «hezekiah» = true) ∧
    (b ∧ ¬h) := by
  refine ⟨by decide, ?_⟩
  unfold future at *
  grind

end Talmud.MessianicYears
