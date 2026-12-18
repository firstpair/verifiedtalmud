import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 98b:2-4. Rav Huna son of Rav Yehoshua questions the scope of Rabbi Shimon’s monetary-cause rule.
MODEL: Compare a general reading g with one limited to intrinsically monetary property i. Assume consequential loss and use d for a separate duty of elimination blocking this basis of liability.
-/
namespace Talmud.IntrinsicValueObjection
open Catalog

def test (v w : Person) (g i d : Prop) := v=«rav-huna-b-r-yehoshua» ∧ w=«shimon-bar-yochai» ∧ (¬d ∧ (g ∨ i))

def attribution2 : List String := ["אמר", "רב", "דימי", "בר", "חנינא", "הא", "דרבה", "מחלוקת", "ר\"ש", "ורבנן", "היא", "לר\"ש", "דאמר", "דבר", "הגורם", "לממון", "כממון", "דמי", "מחייב", "לרבנן", "דאמרי", "דבר", "הגורם", "לממון", "לאו", "כממון", "דמי", "לא", "מחייב"]

def participant (p : Person) : Bool :=
  if p = «rav-dimi-bar-hanina-bk98b» then decide ((attribution2.drop 1).take 4 = ["רב", "דימי", "בר", "חנינא"]) else
  if p = «rabbah-b-nachmani» then decide ((attribution2.drop 6).take 1 = ["דרבה"]) else
  false

theorem criterion (i d : Prop) :
    (participant «rav-dimi-bar-hanina-bk98b» = true ∧
     participant «rabbah-b-nachmani» = true) ∧
    (test «rav-huna-b-r-yehoshua» «shimon-bar-yochai» True i d ∧ ¬test «rav-huna-b-r-yehoshua» «shimon-bar-yochai» False i d ↔ ¬i ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna-b-r-yehoshua»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (g i : Prop) :
    (participant «rav-dimi-bar-hanina-bk98b» = true ∧
     participant «rabbah-b-nachmani» = true) ∧
    (test «rav-huna-b-r-yehoshua» «shimon-bar-yochai» g i False ∧ ¬test «rav-huna-b-r-yehoshua» «shimon-bar-yochai» g i True ↔ g ∨ i) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna-b-r-yehoshua»,«shimon-bar-yochai»] at * <;> grind

end Talmud.IntrinsicValueObjection
