import VerifiedTalmud.Catalog
/-! 87a:10. The function marks the tanna to whom Rav had taught the laws of measures. The flag records that the measure was tilted and drained after pouring. -/
namespace Talmud.WhoTaughtMeasuresHere
open Catalog

def words : List String := ["הרכינה", "ומיצית", "הרי", "הוא", "של", "מוכר:", "כי", "סליק", "רבי", "אלעזר", "אשכחיה", "לזעירי", "אמר", "ליה", "מי", "כאן", "תנא", "דאתנייה", "רב", "מדות", "אחוייה", "רב", "יצחק", "בר", "אבדימי", "א\"ל", "מאי", "קא", "קשיא", "לך", "דתנן", "הרכינה", "ומיצית", "הרי", "הוא", "של", "מוכר"]

def pointedOut (p : Person) : Bool := decide (p = «rav-yitzhak-b-avudimi»)
abbrev sellers (tiltedAndDrained : Bool) := tiltedAndDrained

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 2 = ["רבי", "אלעזר"]) else
  if p = «zeiri» then decide ((words.drop 11).take 1 = ["לזעירי"]) else
  if p = «rav» then decide ((words.drop 17).take 2 = ["דאתנייה", "רב"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 21).take 4 = ["רב", "יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 14).take 6 = ["מי", "כאן", "תנא", "דאתנייה", "רב", "מדות"]) ∧
    (pointedOut «rav-yitzhak-b-avudimi» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 31).take 6 = ["הרכינה", "ומיצית", "הרי", "הוא", "של", "מוכר"]) ∧
    (sellers t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhoTaughtMeasuresHere
