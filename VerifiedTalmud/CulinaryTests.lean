import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CulinaryTests
open Catalog
set_option autoImplicit false

def exempt (p : Person) (s r k : Prop) := p=«rav» ∧ ((s ∧ r) ∨ (¬s ∧ ¬k))

def attribution2 : List String := ["אמר", "רב", "שמואל", "בר", "רב", "יצחק", "אמר", "רב", "כל", "הנאכל", "כמות", "שהוא", "חי", "אין", "בו", "משום", "בישולי", "עובדי", "כוכבים", "בסורא", "מתנו", "הכי", "בפומבדיתא", "מתנו", "הכי", "אמר", "רב", "שמואל", "בר", "רב", "יצחק", "אמר", "רב", "כל", "שאינו", "נאכל", "על", "שולחן", "מלכים", "ללפת", "בו", "את", "הפת", "אין", "בו", "משום", "בישולי", "עובדי", "כוכבים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution2.drop 1).take 9 = ["רב", "שמואל", "בר", "רב", "יצחק", "אמר", "רב", "כל", "הנאכל"]) else
  false

theorem difference (r k : Prop) : (participant «rabbi-shmuel-b-yitzhak» = true) ∧
    ((exempt «rav» True r k ∧ ¬exempt «rav» False r k) ↔ r ∧ k) := by
  refine ⟨by decide, ?_⟩
  unfold exempt at *
  grind

theorem examples (r k : Prop) : (participant «rabbi-shmuel-b-yitzhak» = true) ∧
    ((exempt «rav» False r k ∧ ¬exempt «rav» True r k) ↔ ¬r ∧ ¬k) := by
  refine ⟨by decide, ?_⟩
  unfold exempt at *
  grind

end Talmud.CulinaryTests
