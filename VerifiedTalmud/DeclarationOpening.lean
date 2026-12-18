import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DeclarationOpening
open Catalog

/- SOURCE: Sotah 48a:1–2.
MODELING: Reish Lakish imposes a necessary opening clause on the declarations of other tithes. The two subsequent declarations stand for any two covered by this rule. -/

def admissible (p : Person) (first : Prop) (second : Prop) (poor : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((second → first) ∧ (poor → first))

def attribution2 : List String := ["ולודי", "אשאר", "מעשרות", "אמר", "ריש", "לקיש", "כל", "בית", "שאין", "מתודה", "על", "מעשר", "ראשון", "שוב", "אין", "מתודה", "על", "שאר", "מעשרות", "מאי", "טעמא", "אמר", "אביי", "הואיל", "ופתח", "בו", "הכתוב", "תחילה"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution2.drop 22).take 1 = ["אביי"]) else
  false

theorem criterion (first : Prop) (second : Prop) (poor : Prop) (h : ¬first) : (participant «abaye» = true) ∧
    (admissible «rabbi-shimon-b-lakish» first second poor ↔ ¬second ∧ ¬poor) := by
  refine ⟨by decide, ?_⟩
  unfold admissible at *
  grind

theorem consequence (first : Prop) (second : Prop) (poor : Prop) : (participant «abaye» = true) ∧
    (admissible «rabbi-shimon-b-lakish» first second poor ↔ admissible «rabbi-shimon-b-lakish» first second False ∧ admissible «rabbi-shimon-b-lakish» first False poor) := by
  refine ⟨by decide, ?_⟩
  unfold admissible at *
  grind

end Talmud.DeclarationOpening
