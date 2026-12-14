import VerifiedTalmud.Catalog
/-! 50b:3–5. The record stores the two rulings of the baraita Rav Yosef cites. Method 1 is generalizations and details; method 2 is amplifications and restrictions. -/
namespace Talmud.WoodenVesselsAndTheFlute
open Catalog

def paragraph3 : List String := ["אמר", "רב", "יוסף", "מנא", "אמינא", "דבהא", "פליגי", "דתניא", "כלי", "שרת", "שעשאן", "של", "עץ", "רבי", "פוסל", "ורבי", "יוסי", "בר", "יהודה", "מכשיר", "מאי", "לאו", "בהא", "קמיפלגי", "מאן", "דמכשיר", "סבר", "עיקר", "שירה", "בכלי", "וילפינן", "מאבובא", "דמשה", "ומאן", "דפסיל", "סבר", "עיקר", "שירה", "בפה", "ולא", "ילפינן", "מאבובא", "דמשה"]
def paragraph4 : List String := ["לא", "דכ\"ע", "עיקר", "שירה", "בכלי", "והכא", "בדנין", "אפשר", "משאי", "אפשר", "קמיפלגי", "מאן", "דמכשיר", "סבר", "דנין", "אפשר", "משאי", "אפשר", "ומאן", "דפסיל", "סבר", "לא", "דנין", "אפשר", "משאי", "אפשר"]
def paragraph5 : List String := ["ואיבעית", "אימא", "דכ\"ע", "דעיקר", "שירה", "בפה", "ואין", "דנין", "אפשר", "משאי", "אפשר", "והכא", "במילף", "מנורה", "בכללי", "ופרטי", "או", "ברבויי", "ומיעוטי", "קא", "מיפלגי", "רבי", "דריש", "כללי", "ופרטי", "ר'", "יוסי", "בר", "יהודה", "דריש", "ריבויי", "ומיעוטי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev deemsFit (p : Person) : Option Bool := if p = «rabi» then some false else if p = «rabbi-yose-b-yehudah» then some true else none
abbrev method (p : Person) : Option Nat := if p = «rabi» then some 1 else if p = «rabbi-yose-b-yehudah» then some 2 else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "מנא"]) else
  if p = «rabi» then decide ((words.drop 13).take 2 = ["רבי", "פוסל"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 15).take 5 = ["ורבי", "יוסי", "בר", "יהודה", "מכשיר"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 8).take 12 = ["כלי", "שרת", "שעשאן", "של", "עץ", "רבי", "פוסל", "ורבי", "יוסי", "בר", "יהודה", "מכשיר"]) ∧
    (deemsFit «rabi» = some false ∧ deemsFit «rabbi-yose-b-yehudah» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 90).take 4 = ["רבי", "דריש", "כללי", "ופרטי"]) ∧
    (method «rabi» = some 1 ∧ method «rabbi-yose-b-yehudah» = some 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoodenVesselsAndTheFlute
