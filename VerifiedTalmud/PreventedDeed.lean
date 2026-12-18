import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PreventedDeed
open Catalog
set_option autoImplicit false

def thought (p : Person) (f i c : Prop) := p=«rav-aha-b-yaakov» ∧ (c ↔ f ∨ i)

def attribution13 : List String := ["מחשבה", "רעה", "אין", "הקדוש", "ברוך", "הוא", "מצרפה", "למעשה", "שנאמר", "(תהלים", "סו,", "יח)", "און", "אם", "ראיתי", "בלבי", "לא", "ישמע", "ה'", "ואלא", "מה", "אני", "מקים", "(ירמיהו", "ו,", "יט)", "הנני", "מביא", "אל", "העם", "הזה", "רעה", "פרי", "מחשבותם", "מחשבה", "שעושה", "פרי", "הקב\"ה", "מצרפה", "למעשה", "מחשבה", "שאין", "בה", "פרי", "אין", "הקב\"ה", "מצרפה", "למעשה"]
def attribution14 : List String := ["ואלא", "הא", "דכתיב", "(יחזקאל", "יד,", "ה)", "למען", "תפוש", "את", "[בית]", "ישראל", "בלבם", "אמר", "רב", "אחא", "בר", "יעקב", "ההוא", "בעבודת", "כוכבים", "הוא", "דכתיב", "דאמר", "מר", "חמורה", "עבודת", "כוכבים", "שכל", "הכופר", "בה", "כמודה", "בכל", "התורה", "כולה"]

def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((attribution13.drop 23).take 1 = ["(ירמיהו"]) else
  if p = «ezekiel» then decide ((attribution14.drop 3).take 1 = ["(יחזקאל"]) else
  false

theorem ordinary (f i c : Prop) (h : thought «rav-aha-b-yaakov» f i c) (x : ¬f) : (participant «jeremiah» = true ∧
     participant «ezekiel» = true) ∧
    ((c ↔ i) ∧ (¬i → ¬c)) := by
  refine ⟨by decide, ?_⟩
  unfold thought at *
  grind

theorem changed (f c : Prop) : (participant «jeremiah» = true ∧
     participant «ezekiel» = true) ∧
    ((thought «rav-aha-b-yaakov» f True c ∧ ¬thought «rav-aha-b-yaakov» f False c) ↔ c ∧ ¬f) := by
  refine ⟨by decide, ?_⟩
  unfold thought at *
  grind

end Talmud.PreventedDeed
