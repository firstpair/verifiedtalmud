import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 29b:9-10. Rabbi Simai and Rabbi Yeshevav give competing accounts of Rabbi Akiva’s classification.
MODEL: Use the English explanation that the broader profile reaches the High Priest’s widow case. Restrict comparison to the prohibited unions under discussion. W denotes the exception and M the disputed offspring classification.
-/
namespace Talmud.WidowExceptionProfiles
open Catalog

def test (v : Person) (x m : Prop) := v=«rebbi-simai» ∧ (m ↔ ¬x) ∨ v=«rabbi-yeshevav» ∧ m

def attribution9 : List String := ["ולרבי", "עקיבא", "דאמר", "אין", "קידושין", "תופסין", "בחייבי", "לאוין", "מאי", "בינייהו", "איכא", "בינייהו", "אלמנה", "לכהן", "גדול", "כרבי", "סימאי", "דתניא", "רבי", "סימאי", "אומר", "מן", "הכל", "עושה", "רבי", "עקיבא", "ממזרין", "חוץ", "מאלמנה", "לכהן", "גדול", "שהרי", "אמרה", "תורה", "(ויקרא", "כא,", "ז)", "לא", "יקח", "ולא", "יחלל", "חילולין", "הוא", "עושה", "ואין", "עושה", "ממזרין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution9.drop 0).take 2 = ["ולרבי", "עקיבא"]) else
  false

theorem criterion (x m : Prop) :
    (participant «rabbi-akiva» = true) ∧
    (test «rebbi-simai» x m ∧ test «rabbi-yeshevav» x m ↔ ¬x ∧ m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rebbi-simai»,«rabbi-yeshevav»] at * <;> grind

theorem boundary (x m : Prop) (h : test «rebbi-simai» x m) :
    (participant «rabbi-akiva» = true) ∧
    (test «rabbi-yeshevav» x (¬m) ↔ x) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rebbi-simai»,«rabbi-yeshevav»] at * <;> grind

end Talmud.WidowExceptionProfiles
