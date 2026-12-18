import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AnnualObjection
open Catalog
set_option autoImplicit false

def annual (p : Person) (c r b : Prop) := p=«rava» ∧ c ∧ (c ∧ b → r) ∨ p=«abaye» ∧ ¬r

def attribution14 : List String := ["מ\"ט", "דר'", "יהודה", "אמר", "רבא", "קסבר", "רבי", "יהודה", "חובות", "של", "שנה", "זו", "קריבות", "לשנה", "הבאה"]
def attribution15 : List String := ["איתיביה", "אביי", "פר", "ושעיר", "של", "יום", "הכפורים", "שאבדו", "והפריש", "אחרים", "תחתיהן", "וכן", "שעירי", "ע\"ז", "שאבדו", "והפריש", "אחרים", "תחתיהן", "כולן", "ימותו", "דברי", "רבי", "יהודה", "רבי", "אליעזר", "ורבי", "שמעון", "אומרים", "ירעו", "עד", "שיסתאבו", "וימכרו", "ויפלו", "דמיהם", "לנדבה", "שאין", "חטאת", "צבור", "מתה", "א\"ל"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution14.drop 5).take 3 = ["קסבר", "רבי", "יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution15.drop 23).take 3 = ["רבי", "אליעזר", "ורבי"]) else
  if p = «shimon-bar-yochai» then decide ((attribution15.drop 25).take 3 = ["ורבי", "שמעון", "אומרים"]) else
  false

theorem missing_bridge (c r b : Prop) (x : annual «rava» c r b) (y : annual «abaye» c r b) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (c ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rava» ≠ «abaye» := by decide
  unfold annual at *
  grind

theorem compatibility (c b : Prop) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((∃ r, annual «rava» c r b ∧ annual «abaye» c r b) ↔ c ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rava» ≠ «abaye» := by decide
  unfold annual at *
  constructor
  · grind
  · intro h
    exact ⟨False, by grind⟩

end Talmud.AnnualObjection
