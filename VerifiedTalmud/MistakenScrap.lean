import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MistakenScrap
open Catalog

/- SOURCE: Avodah Zarah 71b:9–10.
MODELING: Fix the mistaken scrap transaction and discovery after taking possession. Model Rava’s distinction between genuine error and the appearance created by payment. -/

def report (p : Person) (paid error appearance : Prop) := p=rava ∧ error ∧ (paid ↔ appearance)

def attribution9 : List String := ["מיתיבי", "הלוקח", "גרוטאות", "מן", "העובדי", "כוכבים", "ומצא", "בהן", "עבודת", "כוכבים", "אם", "עד", "שלא", "נתן", "מעות", "משך", "יחזיר", "אם", "משנתן", "מעות", "משך", "יוליך", "לים", "המלח", "אי", "ס\"ד", "משיכה", "בעובד", "כוכבים", "קונה", "אמאי", "יחזיר", "אמר", "אביי", "משום", "דמיחזי", "כי", "מקח", "טעות"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution9.drop 32).take 3 = ["אמר", "אביי", "משום"]) else
  false

theorem pair (e f a b : Prop) (h : report rava True e a) (k : report rava False f b) : (participant «abaye» = true) ∧
    (e ∧ f ∧ a ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  unfold report at *
  grind

theorem impossible : (participant «abaye» = true) ∧
    (¬∃ g : Prop → Prop, ∀ paid, report rava paid True (g True)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨g,h⟩
  have a:=h True
  have b:=h False
  unfold report at a b; grind

end Talmud.MistakenScrap
