import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PorridgeObjection
open Catalog

/- SOURCE: Beitzah 16a:13–14.
MODELING: Bread and porridge are both nonaccompaniments in the objection. The two truth values record proposed eligibility, not culinary facts. -/

def rulings (p : Person) (bread : Prop) (porridge : Prop) := p=abaye ∧ ¬bread ∧ porridge

def attribution14 : List String := ["מאי", "שנא", "פת", "דלא", "אילימא", "מידי", "דמלפת", "בעינן", "ופת", "לא", "מלפתא", "והא", "דייסא", "נמי", "דלא", "מלפתא", "דאמר", "ר'", "זירא", "הני", "בבלאי", "טפשאי", "דאכלי", "נהמא", "בנהמא", "ואמר", "רב", "נחומי", "בר", "זכריה", "משמיה", "דאביי", "מערבין", "בדייסא", "אלא", "מידי", "דלא", "שכיח", "בעינן", "ופת", "שכיחא", "ודייסא", "לא", "שכיחא"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution14.drop 17).take 2 = ["ר'", "זירא"]) else
  if p = «rav-nehumi-bar-zekharya» then decide ((attribution14.drop 26).take 4 = ["רב", "נחומי", "בר", "זכריה"]) else
  false

theorem failedClassifier (bread : Prop) (porridge : Prop) (rule : Prop) : (participant «rav-zera» = true ∧
     participant «rav-nehumi-bar-zekharya» = true) ∧
    (rulings abaye bread porridge → ¬(rule ↔ bread) ∨ ¬(rule ↔ porridge)) := by
  refine ⟨by decide, ?_⟩
  unfold rulings at *
  grind

theorem requiredDistinction (bread : Prop) (porridge : Prop) (rule : Prop) : (participant «rav-zera» = true ∧
     participant «rav-nehumi-bar-zekharya» = true) ∧
    (rulings abaye bread porridge → ((¬rule ↔ porridge) ↔ (rule ↔ bread))) := by
  refine ⟨by decide, ?_⟩
  unfold rulings at *
  grind

end Talmud.PorridgeObjection
