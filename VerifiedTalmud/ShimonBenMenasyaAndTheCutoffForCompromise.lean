import VerifiedTalmud.Catalog
/-! 6b:11. Treat hearing the parties and knowing which way the judgment inclines as separate conditions. Neither alone closes the opportunity in the stated sequence. If both facts persist once acquired, the model cannot return from a closed opportunity to an open one. -/
namespace Talmud.ShimonBenMenasyaAndTheCutoffForCompromise
open Catalog

def words : List String := ["רבי", "שמעון", "בן", "מנסיא", "אומר", "שנים", "שבאו", "לפניך", "לדין", "עד", "שלא", "תשמע", "דבריהן", "או", "משתשמע", "דבריהן", "ואי", "אתה", "יודע", "להיכן", "דין", "נוטה", "אתה", "רשאי", "לומר", "להן", "צאו", "ובצעו", "משתשמע", "דבריהן", "ואתה", "יודע", "להיכן", "הדין", "נוטה", "אי", "אתה", "רשאי", "לומר", "להן", "צאו", "ובצעו", "שנאמר", "(משלי", "יז,", "יד)", "פוטר", "מים", "ראשית", "מדון", "ולפני", "התגלע", "הריב", "נטוש", "קודם", "שנתגלע", "הריב", "אתה", "יכול", "לנטשו", "משנתגלע", "הריב", "אי", "אתה", "יכול", "לנטשו"]

def mayOffer (heard known : Bool) := !heard || !known

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "מנסיא"]) else
  false

theorem textualCase (h k : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 9).take 4 = ["עד", "שלא", "תשמע", "דבריהן"] ∧
     (words.drop 16).take 6 = ["ואי", "אתה", "יודע", "להיכן", "דין", "נוטה"] ∧
     (words.drop 26).take 2 = ["צאו", "ובצעו"]) ∧
    (mayOffer h k = false ↔ h = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases k <;> decide

theorem consequence (h k i j : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 54).take 3 = ["קודם", "שנתגלע", "הריב"] ∧
     (words.drop 60).take 6 = ["משנתגלע", "הריב", "אי", "אתה", "יכול", "לנטשו"]) ∧
    ((h = true → i = true) → (k = true → j = true) → mayOffer h k = false → mayOffer i j = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases k <;> cases i <;> cases j <;> decide

end Talmud.ShimonBenMenasyaAndTheCutoffForCompromise
