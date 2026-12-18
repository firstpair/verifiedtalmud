import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TeachingRisk
open Catalog
set_option autoImplicit false

def exchange (p : Person) (t l : Nat) (d : Prop) := p=«rabbi-akiva» ∧ (l<t ∧ d)

def attribution12 : List String := ["חמשה", "דברים", "צוה", "ר\"ע", "את", "רבי", "שמעון", "בן", "יוחי", "כשהיה", "חבוש", "בבית", "האסורין", "אמר", "לו", "רבי", "למדני", "תורה", "אמר", "איני", "מלמדך", "אמר", "לו", "אם", "אין", "אתה", "מלמדני", "אני", "אומר", "ליוחי", "אבא", "ומוסרך", "למלכות", "אמר", "לו", "בני", "יותר", "ממה", "שהעגל", "רוצה", "לינק", "פרה", "רוצה", "להניק", "אמר", "לו", "ומי", "בסכנה", "והלא", "עגל", "בסכנה"]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution12.drop 4).take 5 = ["את", "רבי", "שמעון", "בן", "יוחי"]) else
  false

theorem desire (t l : Nat) (d : Prop) (h : exchange «rabbi-akiva» t l d) (k : l>0) : (participant «shimon-bar-yochai» = true) ∧
    (t>0 ∧ ¬(d → t≤l)) := by
  refine ⟨by decide, ?_⟩
  unfold exchange at *
  grind

theorem reverse (t l : Nat) (d : Prop) (h : exchange «rabbi-akiva» t l d) : (participant «shimon-bar-yochai» = true) ∧
    (¬exchange «rabbi-akiva» l t d ∧ t-l>0) := by
  refine ⟨by decide, ?_⟩
  unfold exchange at *
  grind

end Talmud.TeachingRisk
