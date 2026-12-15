import VerifiedTalmud.Catalog
/-! 5a:8. Both examples are prohibited before the omer in Rabbi Yitzhak’s argument. Fresh stalks lack the proposed additional property. Bread has been processed. Each example lacks the distinctive property of the other. -/
namespace Talmud.TwoRepliesForParchedGrain
open Catalog

def words : List String := ["אמר", "לך", "רבי", "יצחק", "לא", "נכתוב", "קרא", "קלי", "ונילף", "מלחם", "וכרמל", "מאי", "פרכת", "אי", "פרכת", "מה", "ללחם", "שכן", "נתרבה", "אצל", "חלה", "כרמל", "יוכיח", "ואי", "משום", "דכרמל", "לא", "נשתנה", "מברייתו", "לחם", "יוכיח", "הלכך", "לוקה", "דמייתר"]

inductive Example where | bread | fresh deriving DecidableEq
abbrev challah (x : Example) := x = .bread
abbrev unchanged (x : Example) := x = .fresh

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 2).take 2 = ["רבי", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 15).take 8 = ["מה", "ללחם", "שכן", "נתרבה", "אצל", "חלה", "כרמל", "יוכיח"]) ∧
    (¬ (∀ x, challah x)) := by
  refine ⟨by decide, ?_⟩
  intro h; exact (by decide : ¬ challah .fresh) (h _)

theorem consequence (x : Example) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 23).take 8 = ["ואי", "משום", "דכרמל", "לא", "נשתנה", "מברייתו", "לחם", "יוכיח"]) ∧
    ((¬ unchanged x ↔ x = .bread) ∧ (¬ challah x ↔ x = .fresh)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TwoRepliesForParchedGrain
