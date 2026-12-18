import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 12a:10-13. Abaye and Rava infer the precaution after atonement from two cases of grazing and sale.
MODEL: For each surplus animal, assume that absent the precaution or an independent impediment direct offering would be available. Hold fixed the observed absence of this route. A common precaution is the proposed explanation.
-/
namespace Talmud.SubstituteGoatArgument
open Catalog

def test (v w : Person) (g p q : Prop) := v=«abaye» ∧ w=«rava» ∧ ((g ∨ p) ∧ (g ∨ q))

def attribution10 : List String := ["אמר", "אביי", "אף", "אנן", "נמי", "תנינא", "פר", "ושעיר", "של", "יוה\"כ", "שאבדו", "והפריש", "אחרים", "תחתיהם", "וכן", "שעירי", "ע\"ז", "שאבדו", "והפריש", "אחרים", "תחתיהן", "כולן", "ימותו", "דברי", "ר'", "יהודה", "ר'", "אלעזר", "ור\"ש", "אומרים", "ירעו", "עד", "שיסתאבו", "וימכרו", "ויפלו", "דמיהן", "לנדבה", "שאין", "חטאת", "צבור", "מתה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution10.drop 23).take 3 = ["דברי", "ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((attribution10.drop 28).take 2 = ["ור\"ש", "אומרים"]) else
  false

theorem criterion (p q : Prop) :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (¬test «abaye» «rava» False p q ↔ ¬p ∨ ¬q) := by
  refine ⟨by decide, ?_⟩
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (p q : Prop) (h : test «abaye» «rava» False p q) :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (¬test «abaye» «rava» False (¬p) q ∧ ¬test «abaye» «rava» False p (¬q)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.SubstituteGoatArgument
