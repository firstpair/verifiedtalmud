import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.InspectionDanger
open Catalog
set_option autoImplicit false

def peril (p : Person) (m d h : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((m ∧ ¬d → ¬h))

def attribution6 : List String := ["וא\"ר", "יהודה", "מעשה", "בארטבין", "אחד", "שהיה", "בודק", "מזוזות", "בשוק", "העליון", "של", "צפורי", "ומצאו", "קסדור", "אחד", "ונטל", "ממנו", "אלף", "זוז", "והאמר", "ר'", "אלעזר", "שלוחי", "מצוה", "אין", "ניזוקין", "היכא", "דקביע", "היזקא", "שאני", "דכתיב", "(שמואל", "א", "טז,", "ב)", "ויאמר", "שמואל", "איך", "אלך", "ושמע", "שאול", "והרגני", "ויאמר", "ה'", "עגלת", "בקר", "תקח", "בידך", "ואמרת", "לזבוח", "לה'", "באתי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution6.drop 0).take 2 = ["וא\"ר", "יהודה"]) else
  if p = «samuel-(prophet)» then decide ((attribution6.drop 35).take 2 = ["ויאמר", "שמואל"]) else
  if p = «king-saul» then decide ((attribution6.drop 40).take 1 = ["שאול"]) else
  false

theorem objection (m d h : Prop) (x : peril «rabbi-elazar-b-pedat» m d h) (q : m ∧ h) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «samuel-(prophet)» = true ∧
     participant «king-saul» = true) ∧
    (d ∧ ¬(m → ¬h)) := by
  refine ⟨by decide, ?_⟩
  unfold peril at *
  grind

theorem scope (m d : Prop) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «samuel-(prophet)» = true ∧
     participant «king-saul» = true) ∧
    ((peril «rabbi-elazar-b-pedat» m d True ∧ peril «rabbi-elazar-b-pedat» m d False) ↔ ¬m ∨ d) := by
  refine ⟨by decide, ?_⟩
  unfold peril at *
  grind

end Talmud.InspectionDanger
