import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.InsulationReportChronology
open Catalog

/- SOURCE: Shabbat 51a:5.
MODELING: Represent Rabbi's original instruction and his acceptance of the earlier ruling relayed by Ishmael son of Yose. Use a strict ordering of report occasions around the transmission. -/

def initial (p : Person) (heard : Nat) (ban : Nat) := p=rabi ∧ ban<heard

def revised (p : Person) (heard : Nat) (permission : Nat) := p=rabi ∧ heard<permission

def attribution5 : List String := ["אמר", "רב", "הונא", "(אמר", "רב)", "אסור", "להטמין", "את", "הצונן", "והתניא", "רבי", "התיר", "להטמין", "את", "הצונן", "לא", "קשיא", "הא", "מקמיה", "דלישמעיה", "מר'", "ישמעאל", "ברבי", "יוסי", "הא", "לבתר", "דלישמעי'", ".", "כי", "הא", "דיתיב", "רבי", "ואמר", "אסור", "להטמין", "את", "הצונן", "אמר", "לפניו", "רבי", "ישמעאל", "ברבי", "יוסי", "אבא", "התיר", "להטמין", "את", "הצונן", "אמר", "כבר", "הורה", "זקן"]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution5.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((attribution5.drop 3).take 2 = ["(אמר", "רב)"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((attribution5.drop 38).take 5 = ["לפניו", "רבי", "ישמעאל", "ברבי", "יוסי"]) else
  false

theorem roomToReconcile (heard : Nat) (ban : Nat) (permission : Nat) : (participant «rav-huna» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yishmael-b-yose» = true) ∧
    (initial rabi heard ban → revised rabi heard permission → ban+2≤permission) := by
  refine ⟨by decide, ?_⟩
  unfold initial revised at *
  grind

theorem minimalChronology (heard : Nat) (ban : Nat) (permission : Nat) : (participant «rav-huna» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yishmael-b-yose» = true) ∧
    (ban+2=permission → (initial rabi heard ban ∧ revised rabi heard permission ↔ heard=ban+1)) := by
  refine ⟨by decide, ?_⟩
  unfold initial revised at *
  grind

end Talmud.InsulationReportChronology
