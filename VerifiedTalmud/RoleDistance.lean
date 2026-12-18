import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RoleDistance
open Catalog
set_option autoImplicit false

def rank (p : Person) (c s : Prop) := p=«mar-ukva» ∧ ((c → ¬s) ∧ (¬c → s))

def attribution11 : List String := ["ונזיפה", "דידן", "כמה", "הוי", "חד", "יומא", "כי", "הא", "דשמואל", "ומר", "עוקבא", "כי", "הוו", "יתבי", "גרס", "שמעתא", "הוה", "יתיב", "מר", "עוקבא", "קמיה", "דשמואל", "ברחוק", "ד'", "אמות", "וכי", "הוו", "יתבי", "בדינא", "הוה", "יתיב", "שמואל", "קמיה", "דמר", "עוקבא", "ברחוק", "ד'", "אמות", "והוו", "חייקי", "ליה", "דוכתא", "למר", "עוקבא", "בציפתא", "ויתיב", "עילויה", "כי", "היכי", "דלישתמען", "מיליה"]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution11.drop 6).take 3 = ["כי", "הא", "דשמואל"]) else
  false

theorem switch (c s u : Prop) (h : rank «mar-ukva» c s) (k : rank «mar-ukva» (¬c) u) : (participant «shmuel-(amora)» = true) ∧
    ((s ↔ ¬u) ∧ (s ∨ u)) := by
  refine ⟨by decide, ?_⟩
  unfold rank at *
  grind

theorem evidence (c s : Prop) (h : rank «mar-ukva» c s) : (participant «shmuel-(amora)» = true) ∧
    ((s → ¬c) ∧ (¬s → c)) := by
  refine ⟨by decide, ?_⟩
  unfold rank at *
  grind

end Talmud.RoleDistance
