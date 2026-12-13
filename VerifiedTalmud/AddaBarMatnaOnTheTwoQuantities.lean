import VerifiedTalmud.Catalog
/-! 41a:10. Code the first aim, becoming hot, as true and the second, becoming lukewarm, as false. Each stated case changes both quantity and aim. On those two cases alone a large amount and the second aim coincide. If one proposed rule looked solely at amount and another solely at the stated aim, they would disagree exactly outside the two observed pairings. No ruling on those other cases is inferred. -/
namespace Talmud.AddaBarMatnaOnTheTwoQuantities
open Catalog

def words : List String := ["גמ׳", "מאי", "קאמר", "אמר", "רב", "אדא", "בר", "מתנא", "הכי", "קאמר", "המיחם", "שפינה", "ממנו", "מים", "חמין", "לא", "יתן", "לתוכן", "מים", "מועטים", "כדי", "שיחמו", "אבל", "נותן", "לתוכו", "מים", "מרובים", "כדי", "להפשירן"]

def described (large warm : Bool) := large != warm

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 4).take 4 = ["רב", "אדא", "בר", "מתנא"]) else
  false

theorem textualCase (l w : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     (words.drop 15).take 7 = ["לא", "יתן", "לתוכן", "מים", "מועטים", "כדי", "שיחמו"] ∧
     (words.drop 22).take 7 = ["אבל", "נותן", "לתוכו", "מים", "מרובים", "כדי", "להפשירן"]) ∧
    (described l w = true ↔ l = !w) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases w <;> decide

theorem consequence (l w : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     (words.drop 10).take 5 = ["המיחם", "שפינה", "ממנו", "מים", "חמין"] ∧
     (words.drop 18).take 2 = ["מים", "מועטים"] ∧
     (words.drop 25).take 2 = ["מים", "מרובים"]) ∧
    (l ≠ (!w) ↔ described l w = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases w <;> decide

end Talmud.AddaBarMatnaOnTheTwoQuantities
