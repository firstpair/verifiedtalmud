import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 98b:8-9. Reish Lakish answers a proposed Amos reading with a present counterpart and Rabbi Yohanan cites Jeremiah instead.
MODEL: Test uniqueness of a three-part parallel using the field guard, town collector and hunger at home. Keep the independent Jeremiah concern separate.
-/
namespace Talmud.PresentParallelChallenge
open Catalog

def test (v w : Person) (f c h j : Prop) := v=«rabbi-shimon-b-lakish» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((¬(f ∧ c ∧ h) ∨ j))

def attribution8 : List String := ["וכן", "אמר", "ר'", "יוחנן", "ייתי", "ולא", "איחמיניה", "א\"ל", "ריש", "לקיש", "מ\"ט", "אילימא", "משום", "דכתיב", "(עמוס", "ה,", "יט)", "כאשר", "ינוס", "איש", "מפני", "הארי", "ופגעו", "הדוב", "[ובא", "הבית]", "וסמך", "ידו", "אל", "הקיר", "ונשכו", "נחש", "בא", "ואראך", "דוגמתו", "בעולם", "הזה", "בזמן", "שאדם", "יוצא", "לשדה", "ופגע", "בו", "סנטר", "דומה", "כמי", "שפגע", "בו", "ארי", "נכנס", "לעיר", "פגע", "בו", "גבאי", "דומה", "כמי", "שפגעו", "דוב", "נכנס", "לביתו", "ומצא", "בניו", "ובנותיו", "מוטלין", "ברעב", "דומה", "כמי", "שנשכו", "נחש"]
def attribution9 : List String := ["אלא", "משום", "דכתיב", "(ירמיהו", "ל,", "ו)", "שאלו", "נא", "וראו", "אם", "ילד", "זכר", "מדוע", "ראיתי", "כל", "גבר", "ידיו", "על", "חלציו", "כיולדה", "ונהפכו", "כל", "פנים", "לירקון"]

def participant (p : Person) : Bool :=
  if p = «amos» then decide ((attribution8.drop 14).take 3 = ["(עמוס", "ה,", "יט)"]) else
  if p = «jeremiah» then decide ((attribution9.drop 3).take 3 = ["(ירמיהו", "ל,", "ו)"]) else
  false

theorem criterion (f c h : Prop) :
    (participant «amos» = true ∧
     participant «jeremiah» = true) ∧
    (¬test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» f c h False ↔ f ∧ c ∧ h) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (f c h j : Prop) (q : ¬test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» f c h False) :
    (participant «amos» = true ∧
     participant «jeremiah» = true) ∧
    ((test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» f c h j ↔ j) ∧ test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» f c False False) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.PresentParallelChallenge
