import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.IntendedCredit
open Catalog
set_option autoImplicit false

def credited (p : Person) (i o d : Prop) := p=«rav-ashi» ∧ (d ∨ (i ∧ o ∧ ¬d))

def attribution12 : List String := ["מאי", "(מלאכי", "ג,", "טז)", "ולחושבי", "שמו", "אמר", "רב", "אשי", "חשב", "אדם", "לעשות", "מצוה", "ונאנס", "ולא", "עשאה", "מעלה", "עליו", "הכתוב", "כאילו", "עשאה"]

def participant (p : Person) : Bool :=
  if p = «malachi» then decide ((attribution12.drop 1).take 1 = ["(מלאכי"]) else
  false

theorem shortfall (i o d : Prop) : (participant «malachi» = true) ∧
    ((credited «rav-ashi» i o d ∧ ¬d) ↔ i ∧ o ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  unfold credited at *
  grind

theorem difference (i d : Prop) : (participant «malachi» = true) ∧
    ((credited «rav-ashi» i True d ∧ ¬credited «rav-ashi» i False d) ↔ i ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  unfold credited at *
  grind

end Talmud.IntendedCredit
