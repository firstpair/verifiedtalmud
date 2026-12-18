import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LampRationales
open Catalog
set_option autoImplicit false

def grounds (p : Person) (s r u : Prop) := p=«rabbi-yirmeyah» ∧ (¬r ∧ (s → ¬u))

def attribution1 : List String := ["אין", "זקוק", "לה", "ומותר", "להשתמש", "לאורה", "א\"ר", "זירא", "אמר", "רב", "מתנה", "ואמרי", "לה", "א\"ר", "זירא", "אמר", "רב", "פתילות", "ושמנים", "שאמרו", "חכמים", "אין", "מדליקין", "בהן", "בשבת", "מדליקין", "בהן", "בחנוכה", "בין", "בחול", "בין", "בשבת", "א\"ר", "ירמיה", "מאי", "טעמא", "דרב", "קסבר", "כבתה", "אין", "זקוק", "לה", "ואסור", "להשתמש", "לאורה"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution1.drop 11).take 4 = ["ואמרי", "לה", "א\"ר", "זירא"]) else
  if p = «rav-matenah» then decide ((attribution1.drop 9).take 2 = ["רב", "מתנה"]) else
  if p = «rav» then decide ((attribution1.drop 15).take 3 = ["אמר", "רב", "פתילות"]) else
  false

theorem both (r u : Prop) : (participant «rav-zera» = true ∧
     participant «rav-matenah» = true ∧
     participant «rav» = true) ∧
    ((grounds «rabbi-yirmeyah» False r u ∧ grounds «rabbi-yirmeyah» True r u) ↔ ¬r ∧ ¬u) := by
  refine ⟨by decide, ?_⟩
  unfold grounds at *
  grind

theorem difference (r u : Prop) : (participant «rav-zera» = true ∧
     participant «rav-matenah» = true ∧
     participant «rav» = true) ∧
    ((grounds «rabbi-yirmeyah» False r u ∧ ¬grounds «rabbi-yirmeyah» True r u) ↔ ¬r ∧ u) := by
  refine ⟨by decide, ?_⟩
  unfold grounds at *
  grind

end Talmud.LampRationales
