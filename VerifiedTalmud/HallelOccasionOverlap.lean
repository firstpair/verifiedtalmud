import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 117a:7. Rav Yehuda reports Shmuel’s discussion of the occasions for Hallel.
MODEL: Model the prophetic ordinance for appointed times and deliverance from distress. Distinguish a crisis in progress from its resolution and assume no independent trigger.
-/
namespace Talmud.HallelOccasionOverlap
open Catalog

def test (v w : Person) (p c d : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«shmuel-(amora)» ∧ (p ∨ (c ∧ d))

def attribution7 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "שיר", "שבתורה", "משה", "וישראל", "אמרוהו", "בשעה", "שעלו", "מן", "הים", "והלל", "זה", "מי", "אמרו", "נביאים", "שביניהן", "תקנו", "להן", "לישראל", "שיהו", "אומרין", "אותו", "על", "כל", "פרק", "ופרק", "ועל", "כל", "צרה", "וצרה", "שלא", "תבא", "עליהן", "ולכשנגאלין", "אומרים", "אותו", "על", "גאולתן"]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution7.drop 7).take 1 = ["משה"]) else
  false

theorem criterion (p c : Prop) :
    (participant «moses» = true) ∧
    (test «rav-yehudah-b-yechezkel» «shmuel-(amora)» p c True ∧ ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» p c False ↔ c ∧ ¬p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

theorem boundary (p c d : Prop) (h : test «rav-yehudah-b-yechezkel» «shmuel-(amora)» p c d) :
    (participant «moses» = true) ∧
    ((¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» False c d → p) ∧ (¬p → c ∧ d)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

end Talmud.HallelOccasionOverlap
