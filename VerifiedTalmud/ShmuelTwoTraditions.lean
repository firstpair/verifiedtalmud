import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 108b:10-11. Shmuel reports both rulings. The Gemara rejects assigning both to his father since Levi must account for one.
MODEL: Model the two-source premise as one report each. Preserve both possible assignments and infer no rule of practice.
-/
namespace Talmud.ShmuelTwoTraditions
open Catalog

def test (v : Person) (wine other : Person) := v=«shmuel-(amora)» ∧ (wine=«avuha-di-shmuel» ∨ wine=«levi-b-sisi») ∧ (other=«avuha-di-shmuel» ∨ other=«levi-b-sisi») ∧ wine≠other

def attribution10 : List String := ["מהו", "למימץ", "ולמיפתח", "אמר", "ליה", "זו", "לא", "שמעתי", "כיוצא", "בה", "שמעתי", "דאמר", "ר'", "זירא", "זימנין", "א\"ל", "משמיה", "דרב", "מתנה", "וזימנין", "אמר", "לה", "משמיה", "דמר", "עוקבא", "ותרווייהו", "משמיה", "דאבוה", "דשמואל", "ולוי", "אמרין", "חד", "אמר", "יין", "בתוך", "העין", "אסור", "על", "גב", "העין", "מותר", "וחד", "אמר", "רוק", "תפל", "[אפילו]", "על", "גב", "העין", "אסור"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution10.drop 13).take 1 = ["זירא"]) else
  if p = «rav-matenah» then decide ((attribution10.drop 17).take 2 = ["דרב", "מתנה"]) else
  if p = «mar-ukva» then decide ((attribution10.drop 23).take 2 = ["דמר", "עוקבא"]) else
  false

theorem criterion (x y : Person) (_h : test «shmuel-(amora)» x y) :
    (participant «rav-zera» = true ∧
     participant «rav-matenah» = true ∧
     participant «mar-ukva» = true) ∧
    ((x=«avuha-di-shmuel» ↔ y=«levi-b-sisi») ∧ (x=«levi-b-sisi» ↔ y=«avuha-di-shmuel»)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«avuha-di-shmuel»,«levi-b-sisi»] at * <;> grind

theorem boundary (x y : Person) (_h : test «shmuel-(amora)» x y) :
    (participant «rav-zera» = true ∧
     participant «rav-matenah» = true ∧
     participant «mar-ukva» = true) ∧
    (test «shmuel-(amora)» y x ∧ x≠y ∧ test «shmuel-(amora)» «avuha-di-shmuel» «levi-b-sisi» ∧ test «shmuel-(amora)» «levi-b-sisi» «avuha-di-shmuel») := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«avuha-di-shmuel»,«levi-b-sisi»] at * <;> grind

end Talmud.ShmuelTwoTraditions
