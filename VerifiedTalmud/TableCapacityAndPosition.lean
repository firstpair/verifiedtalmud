import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 3a:4-7. Rav Shmuel bar Isaac requires capacity for the table while Rav Nahman bar Isaac objects that the reported dispute may concern actual placement.
MODEL: Fix room for the occupant and position inside. Contrast a failed capacity test with the objection’s large-sukkah scenario where the table is outside. These classify issues, not final rulings.
-/
namespace Talmud.TableCapacityAndPosition
open Catalog

def test (v : Person) (c o : Prop) := v=«rabbi-shmuel-b-yitzhak» ∧ ¬c ∨ v=«rav-nahman-b-yitzhak» ∧ c ∧ o

def attribution4 : List String := ["אמר", "רב", "שמואל", "בר", "יצחק", "הלכה", "צריכה", "שתהא", "מחזקת", "ראשו", "ורובו", "ושולחנו", "א\"ל", "רבי", "אבא", "כמאן", "כב\"ש", "א\"ל", "אלא", "כמאן"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution4.drop 12).take 4 = ["א\"ל", "רבי", "אבא", "כמאן"]) else
  false

theorem criterion (c o : Prop) :
    (participant «rabbi-abba» = true) ∧
    (test «rabbi-shmuel-b-yitzhak» c o ∨ test «rav-nahman-b-yitzhak» c o ↔ ¬c ∨ o) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shmuel-b-yitzhak»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (c o : Prop) (h : test «rav-nahman-b-yitzhak» c o) :
    (participant «rabbi-abba» = true) ∧
    (¬test «rabbi-shmuel-b-yitzhak» c o ∧ ¬test «rav-nahman-b-yitzhak» c False ∧ ¬test «rabbi-shmuel-b-yitzhak» c False) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shmuel-b-yitzhak»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.TableCapacityAndPosition
