import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 29a:9. Rabbi Shimon ben Elazar’s fruit shares are applied to eruv by a report in Rav’s name.
MODEL: Count complete separate portions of nuts and peaches without combining kinds. Ten nuts or five peaches suffice per share.
-/
namespace Talmud.FruitEruvPortions
open Catalog

def test (v w : Person) (n : Prop) (x y : Nat) := v=«rabbi-shimon-b-elazar» ∧ w=«rav» ∧ ((n ∧ 10*y≤x) ∨ (¬n ∧ 5*y≤x))

def attribution9 : List String := ["מיתיבי", "ר\"ש", "בן", "אלעזר", "אומר", "עוכלא", "תבלין", "וליטרא", "ירק", "ועשרה", "אגוזין", "וחמשה", "אפרסקין", "ושני", "רמונים", "ואתרוג", "אחד", "ואמר", "גורסק", "בר", "דרי", "משמיה", "דרב", "מנשיא", "בר", "שגובלי", "משמיה", "דרב", "וכן", "לעירוב", "והני", "נמי", "ליהוו", "כי", "אפרסקין"]

def participant (p : Person) : Bool :=
  if p = «gursak-bar-darei» then decide ((attribution9.drop 18).take 3 = ["גורסק", "בר", "דרי"]) else
  if p = «rav-menashya-bar-sheguvlei» then decide ((attribution9.drop 22).take 4 = ["דרב", "מנשיא", "בר", "שגובלי"]) else
  false

theorem criterion (x y : Nat) :
    (participant «gursak-bar-darei» = true ∧
     participant «rav-menashya-bar-sheguvlei» = true) ∧
    (test «rabbi-shimon-b-elazar» «rav» True (x+x) y ↔ test «rabbi-shimon-b-elazar» «rav» False x y) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-elazar»,«rav»] at * <;> grind

theorem boundary (x y : Nat) (h : test «rabbi-shimon-b-elazar» «rav» False x y) :
    (participant «gursak-bar-darei» = true ∧
     participant «rav-menashya-bar-sheguvlei» = true) ∧
    (¬test «rabbi-shimon-b-elazar» «rav» True x y ↔ x-5*y<5*y) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-elazar»,«rav»] at * <;> grind

end Talmud.FruitEruvPortions
