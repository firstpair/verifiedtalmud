import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LeviteReceipt
open Catalog
set_option autoImplicit false

def assignment (p : Person) (l e : Prop) := p=«rabbi-elazar-b-azaryah» ∧ (¬l ∨ ¬e)

def attribution9 : List String := ["מעשר", "ראשון", "דלוי", "הוא", "כרבי", "אלעזר", "בן", "עזריה", "דתניא", "תרומה", "לכהן", "מעשר", "ראשון", "ללוי", "דברי", "ר'", "עקיבא", "ר'", "אלעזר", "בן", "עזריה", "אומר", "אף", "לכהן"]
def attribution10 : List String := ["אימר", "דאמר", "ר'", "אלעזר", "בן", "עזריה", "אף", "לכהן", "לכהן", "ולא", "ללוי", "מי", "אמר", "אין", "לבתר", "דקנסינהו", "עזרא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution9.drop 14).take 3 = ["דברי", "ר'", "עקיבא"]) else
  if p = «ezra» then decide ((attribution10.drop 15).take 2 = ["דקנסינהו", "עזרא"]) else
  false

theorem before (l : Prop) : (participant «rabbi-akiva» = true ∧
     participant «ezra» = true) ∧
    (assignment «rabbi-elazar-b-azaryah» l False ∧ (assignment «rabbi-elazar-b-azaryah» l True ↔ ¬l)) := by
  refine ⟨by decide, ?_⟩
  unfold assignment at *
  grind

theorem distinction (l : Prop) (x : ¬assignment «rabbi-elazar-b-azaryah» l True) : (participant «rabbi-akiva» = true ∧
     participant «ezra» = true) ∧
    (l ∧ assignment «rabbi-elazar-b-azaryah» l False) := by
  refine ⟨by decide, ?_⟩
  unfold assignment at *
  grind

end Talmud.LeviteReceipt
