import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SurplusAndExclusion
open Catalog

/- SOURCE: Zevachim 103a:10–11.
MODELING: Contrast Nahman's proposed exclusion for surplus-funded offerings with Hamnuna's challenge from retraction. Distinguish logical agreement with a reported view from its availability as continuing support. -/

def reading (p : Person) (surplus : Prop) (excluded : Prop) := p=«rav-nachman-b-yaakov» ∧ (surplus → excluded)

def older (p : Person) (surplus : Prop) (priests : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (surplus → ¬priests)

def support (surplus : Prop) (priests : Prop) (retracted : Prop) := ¬retracted ∧ (surplus → ¬priests)

def attribution10 : List String := ["וכן", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "פרט", "לעולה", "הבאה", "מן", "המותרות"]
def attribution11 : List String := ["א\"ל", "רב", "המנונא", "לרב", "נחמן", "כמאן", "כרבי", "יהודה", "הא", "הדר", "ביה", "דתניא", "ששה", "לנדבה", "לעולה", "הבאה", "מן", "המותרות", "שלא", "יהו", "כהנים", "זכאין", "בעורה", "דברי", "רבי", "יהודה"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution10.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((attribution10.drop 5).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution11.drop 1).take 2 = ["רב", "המנונא"]) else
  false

theorem effectOfRetraction (surplus : Prop) (priests : Prop) (retracted : Prop) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbah-b-avuha» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (older «rabbi-yehudah-b-ilai» surplus priests ∧ ¬support surplus priests retracted ↔ retracted ∧ (surplus → ¬priests)) := by
  refine ⟨by decide, ?_⟩
  unfold older support at *
  grind

theorem matchingInterpretations (surplus : Prop) (excluded : Prop) (priests : Prop) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbah-b-avuha» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((excluded ↔ ¬priests) → (reading «rav-nachman-b-yaakov» surplus excluded ↔ older «rabbi-yehudah-b-ilai» surplus priests)) := by
  refine ⟨by decide, ?_⟩
  unfold reading older at *
  grind

end Talmud.SurplusAndExclusion
