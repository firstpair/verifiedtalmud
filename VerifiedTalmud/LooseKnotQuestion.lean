import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LooseKnotQuestion
open Catalog
set_option autoImplicit false

def concern (p : Person) (a l c : Prop) := p=«rav-yosef-b-chiyya» ∧ ((a ∨ l) ∧ c)

def attribution2 : List String := ["תנא", "דבי", "מנשיא", "עז", "שחקק", "לה", "בין", "קרניה", "יוצאה", "באפסר", "בשבת", "בעי", "רב", "יוסף", "תחב", "לה", "בזקנה", "מהו", "כיון", "דאי", "מנתח", "לה", "כאיב", "לה", "לא", "אתיא", "לנתוחה", "או", "דילמא", "זימנין", "דרפי", "ונפיל", "ואתי", "לאתויי", "ד\"א", "ברה\"ר", "תיקו"]

def participant (p : Person) : Bool :=
  if p = «school-of-menashiya-shabbat» then decide ((attribution2.drop 1).take 2 = ["דבי", "מנשיא"]) else
  false

theorem residual (l c : Prop) : (participant «school-of-menashiya-shabbat» = true) ∧
    ((concern «rav-yosef-b-chiyya» False l c ↔ l ∧ c) ∧ (¬c → ¬ concern «rav-yosef-b-chiyya» True l c)) := by
  refine ⟨by decide, ?_⟩
  unfold concern at *
  grind

theorem pull (a l c : Prop) : (participant «school-of-menashiya-shabbat» = true) ∧
    ((concern «rav-yosef-b-chiyya» a l c ∧ ¬ concern «rav-yosef-b-chiyya» False l c) ↔ a ∧ ¬l ∧ c) := by
  refine ⟨by decide, ?_⟩
  unfold concern at *
  grind

end Talmud.LooseKnotQuestion
