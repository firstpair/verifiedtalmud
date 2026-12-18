import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FrankincenseContexts
open Catalog
set_option autoImplicit false

def measure (p : Person) (b : Prop) (s e : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (e=s ∧ ((b ∧ s=2) ∨ (¬b ∧ s=1)))

def attribution5 : List String := ["וא\"ר", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "מחלוקת", "בלבונה", "הבאה", "עם", "המנחה", "אבל", "בלבונה", "הבאה", "בבזיכין", "דברי", "הכל", "שני", "קמצין", "בתחילה", "ושני", "קמצין", "בסוף"]
def attribution4 : List String := ["וא\"ר", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "מחלוקת", "בלבונה", "הבאה", "עם", "המנחה", "אבל", "בלבונה", "הבאה", "בפני", "עצמה", "ד\"ה", "קומץ", "בתחילה", "וקומץ", "בסוף", "להכי", "איצטריך", "אשר", "על", "המנחה", "דבהדי", "מנחה", "אין", "בפני", "עצמה", "לא"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((attribution4.drop 1).take 3 = ["יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 4).take 2 = ["א\"ר", "יוחנן"]) else
  false

abbrev sharedReport := attribution4.take 11 = attribution5.take 11 ∧ attribution5.take 6 = ["וא\"ר", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן"]

theorem finalCount (b : Prop) (s e : Nat) (h : measure «rabbi-yochanan-b-napacha» b s e) : (sharedReport ∧ participant «rav-yitzhak-b-yosef» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((b ↔ e=2) ∧ (¬b ↔ e=1)) := by
  refine ⟨by decide, ?_⟩
  unfold measure at *
  grind

theorem noLoss (b : Prop) (s e d : Nat) (h : measure «rabbi-yochanan-b-napacha» b s e) (x : d>0) : (sharedReport ∧ participant «rav-yitzhak-b-yosef» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬measure «rabbi-yochanan-b-napacha» b s (e-d) ∧ ¬measure «rabbi-yochanan-b-napacha» (¬b) s (e-d)) := by
  refine ⟨by decide, ?_⟩
  unfold measure at *
  grind

end Talmud.FrankincenseContexts
