import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TeachingMood
open Catalog
set_option autoImplicit false

def phase (p : Person) (b j : Prop) := p=«rabbah-b-nachmani» ∧ ((j ↔ b))

def attribution14 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "וכן", "לדבר", "הלכה", "אמר", "רב", "נחמן", "וכן", "לחלום", "טוב"]
def attribution15 : List String := ["איני", "והאמר", "רב", "גידל", "אמר", "רב", "כל", "ת\"ח", "היושב", "לפני", "רבו", "ואין", "שפתותיו", "נוטפות", "מר", "תכוינה", "שנאמר", "(שיר", "השירים", "ה,", "יג)", "שפתותיו", "שושנים", "נוטפות", "מור", "עובר", "אל", "תקרי", "שושנים", "אלא", "ששונים", "אל", "תקרי", "מור", "עובר", "אלא", "מר", "עבר"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution14.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution14.drop 3).take 4 = ["אמר", "רב", "וכן", "לדבר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution14.drop 9).take 2 = ["רב", "נחמן"]) else
  if p = «rav-giddel» then decide ((attribution15.drop 2).take 2 = ["רב", "גידל"]) else
  false

theorem transition (b j k : Prop) (h : phase «rabbah-b-nachmani» b j) (x : phase «rabbah-b-nachmani» (¬b) k) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-giddel» = true) ∧
    ((k ↔ ¬j) ∧ ¬(j ∧ k)) := by
  refine ⟨by decide, ?_⟩
  unfold phase at *
  grind

theorem contrast (b j t : Prop) (h : phase «rabbah-b-nachmani» b j) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-giddel» = true) ∧
    (((j ↔ t) ↔ (b ↔ t))) := by
  refine ⟨by decide, ?_⟩
  unfold phase at *
  grind

end Talmud.TeachingMood
