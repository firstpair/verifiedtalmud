import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CreditorSlip
open Catalog
set_option autoImplicit false

def receipt (p : Person) (t v a : Prop) := p=«rav» ∧ ((v ↔ t) ∧ (a → ¬t))

def attribution18 : List String := ["אם", "יש", "עמהן", "סמפונות", "יעשה", "מה", "שבסמפונות:", "אמר", "רב", "ירמיה", "בר", "אבא", "אמר", "רב", "סמפון", "היוצא", "מתחת", "ידי", "מלוה", "אע\"פ", "שכתוב", "בכתב", "ידו", "אינו", "אלא", "כמשחק", "ופסול"]
def attribution21 : List String := ["כדאמר", "רב", "ספרא", "שנמצא", "בין", "שטרות", "קרועין", "הכא", "נמי", "שמצאו", "בין", "שטרות", "קרועין"]

def participant (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((attribution18.drop 7).take 5 = ["אמר", "רב", "ירמיה", "בר", "אבא"]) else
  if p = «rav-safra» then decide ((attribution21.drop 0).take 3 = ["כדאמר", "רב", "ספרא"]) else
  false

theorem advance (t v a : Prop) (h : receipt «rav» t v a) (x : a) : (participant «rav-yirmeyah-b-abba» = true ∧
     participant «rav-safra» = true) ∧
    (¬v ∧ ¬t) := by
  refine ⟨by decide, ?_⟩
  unfold receipt at *
  grind

theorem torn (t v a : Prop) (h : receipt «rav» t v a) (x : v) : (participant «rav-yirmeyah-b-abba» = true ∧
     participant «rav-safra» = true) ∧
    (t ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold receipt at *
  grind

end Talmud.CreditorSlip
