import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 17a:6. Rav Pappa assimilates natron to metal and Rabbi Yohanan reports the joint classification.
MODEL: Compare the textual vessel condition for diluted drinks kept overnight with a metal-only test. This is historical classification only, not a health claim.
-/
namespace Talmud.NatronClassExtension
open Catalog

def test (v w : Person) (o m n : Prop) := v=«rav-pappa» ∧ w=«rabbi-yochanan-b-napacha» ∧ (o ∧ (m ∨ n))

def attribution6 : List String := ["והשותה", "משקין", "מזוגין", "שעבר", "עליהן", "הלילה", "אמר", "רב", "יהודה", "אמר", "שמואל", "והוא", "שלנו", "בכלי", "מתכות", "אמר", "רב", "פפא", "וכלי", "נתר", "ככלי", "מתכות", "דמו", "וכן", "אמר", "רבי", "יוחנן", "והוא", "שלנו", "בכלי", "מתכות", "וכלי", "נתר", "ככלי", "מתכות", "דמו"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution6.drop 7).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution6.drop 10).take 1 = ["שמואל"]) else
  false

theorem criterion (o m n : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (test «rav-pappa» «rabbi-yochanan-b-napacha» o m n ∧ ¬test «rav-pappa» «rabbi-yochanan-b-napacha» o m False ↔ o ∧ n ∧ ¬m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (o m n : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((test «rav-pappa» «rabbi-yochanan-b-napacha» o m n ↔ test «rav-pappa» «rabbi-yochanan-b-napacha» (¬o) m n) ↔ ¬m ∧ ¬n) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.NatronClassExtension
