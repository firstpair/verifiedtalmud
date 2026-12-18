import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 16a:10-13. Rav Sheshet’s interruption of work is reconciled with the permission to work by distinguishing the two paragraphs.
MODEL: For an otherwise valid recitation suppose a single pause from the start of the first paragraph. Let the second follow immediately and measure in common units.
-/
namespace Talmud.WorkersShemaBreak
open Catalog

def test (v : Person) (a b p : Nat) := v=«rav-sheshet» ∧ (0<a ∧ 0<b ∧ a≤p ∧ p≤a+b)

def attribution10 : List String := ["רמי", "ליה", "רב", "מרי", "ברה", "דבת", "שמואל", "לרבא", "תנן", "האומנין", "קורין", "בראש", "האילן", "ובראש", "הנדבך", "אלמא", "לא", "בעי", "כונה", "ורמינהי", "הקורא", "את", "שמע", "צריך", "שיכוין", "את", "לבו", "שנאמר", "שמע", "ישראל", "ולהלן", "הוא", "אומר", "(דברים", "כז,", "ט)", "הסכת", "ושמע", "ישראל", "מה", "להלן", "בהסכת", "אף", "כאן", "בהסכת"]

def participant (p : Person) : Bool :=
  if p = «rav-mari-son-of-shmuels-daughter» then decide ((attribution10.drop 2).take 5 = ["רב", "מרי", "ברה", "דבת", "שמואל"]) else
  if p = «rava» then decide ((attribution10.drop 7).take 2 = ["לרבא", "תנן"]) else
  false

theorem criterion (a b p : Nat) (h : test «rav-sheshet» a b p) :
    (participant «rav-mari-son-of-shmuels-daughter» = true ∧
     participant «rava» = true) ∧
    (a+b-p≤b ∧ (a+b-p=b ↔ p=a)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b p : Nat) (h : test «rav-sheshet» a b p) :
    (participant «rav-mari-son-of-shmuels-daughter» = true ∧
     participant «rava» = true) ∧
    (test «rav-sheshet» a b (p+1) ↔ 0<a+b-p) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.WorkersShemaBreak
