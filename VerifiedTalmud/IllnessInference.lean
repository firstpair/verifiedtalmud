import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.IllnessInference
open Catalog
set_option autoImplicit false

def account (p : Person) (f l s : Prop) := (p=«abaye» ∧ (s ∨ f)) ∨ (p=«rava» ∧ (s ∨ l))

def attribution10 : List String := ["אמר", "רב", "אושעיא", "כל", "הממרק", "עצמו", "לעבירה", "חבורות", "ופצעין", "יוצאין", "בו", "שנאמר", "(משלי", "כ,", "ל)", "חבורות", "פצע", "תמרוק", "ברע", "ולא", "עוד", "אלא", "שנדון", "בהדרוקן", "שנאמר", "(משלי", "כ,", "ל)", "ומכות", "חדרי", "בטן", "אמר", "רב", "נחמן", "בר", "יצחק", ".", "סימן", "לעבירה", "הדרוקן"]
def attribution12 : List String := ["שמואל", "הקטן", "חש", "ביה", "אמר", "רבש\"ע", "מי", "מפיס", "איתסי", "אביי", "חש", "ביה", "אמר", "רבא", "ידענא", "ביה.", "בנחמני", "דמכפין", "נפשיה", "רבא", "חש", "ביה", "והא", "רבא", "הוא", "דאמר", "נפישי", "קטילי", "קדר", "מנפיחי", "כפן", "שאני", "רבא", "דאנסי", "ליה", "רבנן", "בעידניה", "בעל", "כורחיה"]

def participant (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((attribution10.drop 1).take 2 = ["רב", "אושעיא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((attribution10.drop 32).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «shmuel-the-little» then decide ((attribution12.drop 0).take 2 = ["שמואל", "הקטן"]) else
  false

theorem challenge (f l : Prop) (x : account «abaye» f l False) (y : account «rava» f l False) : (participant «rav-hoshaya» = true ∧
     participant «rav-nahman-b-yitzhak» = true ∧
     participant «shmuel-the-little» = true) ∧
    (¬(∀ s : Prop, account «abaye» f l s ∧ account «rava» f l s → s) ∧ (f ∧ l)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «abaye» ≠ «rava» := by decide
  refine ⟨fun h => h False ⟨x,y⟩, ?_⟩
  unfold account at *
  grind

theorem minimal (f l : Prop) : (participant «rav-hoshaya» = true ∧
     participant «rav-nahman-b-yitzhak» = true ∧
     participant «shmuel-the-little» = true) ∧
    (((∀ s : Prop, account «abaye» f l s ∧ account «rava» f l s → s) ↔ ¬(f ∧ l))) := by
  refine ⟨by decide, ?_⟩
  have distinct : «abaye» ≠ «rava» := by decide
  unfold account
  constructor
  · intro h
    have z := h False
    grind
  · intro h s
    grind

end Talmud.IllnessInference
