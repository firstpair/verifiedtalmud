import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 85b:13-14. Rav Ḥanina of Sura applies Ulla’s condition to the later clause, implying the earlier one a fortiori.
MODEL: Represent acceptance of the exception in each clause. The reverse inference is left open.
-/
namespace Talmud.FireRecensions
open Catalog

def test (v : Person) (authority : Person) (earlier later : Prop) := v=«rav-hanina-from-sura» ∧ authority=«ulla» ∧ (later → earlier)

def attribution13 : List String := ["רב", "מרי", "מתני", "ארישא", "רב", "חנינא", "מסורא", "מתני", "אסיפא", "העצמות", "והגידין", "והקרנים", "והטלפים", "בזמן", "שמחוברין", "יעלו", "פרשו", "לא", "יעלו", "אמר", "עולא", "לא", "שנו", "אלא", "שלא", "משלה", "בהן", "האור", "אבל", "משלה", "בהן", "האור", "יעלו"]

def participant (p : Person) : Bool :=
  if p = «rav-mari» then decide ((attribution13.drop 0).take 2 = ["רב", "מרי"]) else
  false

theorem pressure (e l : Prop) (h : test «rav-hanina-from-sura» «ulla» e l) (k : l) :
    (participant «rav-mari» = true) ∧
    (e ∧ ¬test «rav-hanina-from-sura» «ulla» False l) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-hanina-from-sura»,«ulla»] at * <;> grind

theorem converse (e : Prop) :
    (participant «rav-mari» = true) ∧
    ((test «rav-hanina-from-sura» «ulla» e True ∧ test «rav-hanina-from-sura» «ulla» e False) ↔ e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-hanina-from-sura»,«ulla»] at * <;> grind

end Talmud.FireRecensions
