import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SettlementCount
open Catalog
set_option autoImplicit false

def crosses (p : Person) (direct : Nat) := p = «rav-yosef-b-chiyya» ∧ 3 ≤ direct

def cite0 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יוסי", "אמר", "רב", "יוסף", "ובלבד", "שלא", "יעשנה", "שכונה", "וכמה", "שכונה", "תנא", "אין", "שכונה", "פחותה", "משלשה", "בני", "אדם"]
def cite1 : List String := ["ולחוש", "דלמא", "אזיל", "האי", "ישראל", "ומזבין", "לחד", "עובד", "כוכבים", "ואזיל", "היאך", "ומזבין", "לה", "לתרי", "אמר", "אביי", "אלפני", "מפקדינן", "אלפני", "דלפני", "לא", "מפקדינן:"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((cite0.drop 0).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((cite0.drop 3).take 3 = ["אמר", "שמואל", "הלכה"]) else
  if p = «abaye» then decide ((cite1.drop 14).take 3 = ["אמר", "אביי", "אלפני"]) else
  false

private theorem inference_core (a b : Nat) :
    (crosses «rav-yosef-b-chiyya» (a+b) ∧ ¬crosses «rav-yosef-b-chiyya» a) ↔ a<3 ∧ 3-a ≤ b := by
  unfold crosses at *
  grind

theorem inference (a b : Nat) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «abaye» = true) ∧
    ((crosses «rav-yosef-b-chiyya» (a+b) ∧ ¬crosses «rav-yosef-b-chiyya» a) ↔ a<3 ∧ 3-a ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold crosses at *
  grind

private theorem minimum_core (x y : Nat) (h : 0 < x) (k : x < 3)
    (m : crosses «rav-yosef-b-chiyya» (x+y)) (small : ¬crosses «rav-yosef-b-chiyya» (x+y-1)) :
    (x=1 ∧ y=2) ∨ (x=2 ∧ y=1) := by
  unfold crosses at *
  grind

theorem minimum (x y : Nat) (h : 0 < x) (k : x < 3)
    (m : crosses «rav-yosef-b-chiyya» (x+y)) (small : ¬crosses «rav-yosef-b-chiyya» (x+y-1)) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «abaye» = true) ∧
    ((x=1 ∧ y=2) ∨ (x=2 ∧ y=1)) := by
  refine ⟨by decide, ?_⟩
  unfold crosses at *
  grind

end Talmud.SettlementCount
