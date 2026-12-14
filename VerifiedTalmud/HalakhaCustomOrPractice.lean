import VerifiedTalmud.Catalog
/-! 72a:4. Value 3 is a stated halakha, 2 a custom, and 1 a practice of the people. Count one for each of the three amoraim. -/
namespace Talmud.HalakhaCustomOrPractice
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "הלכה", "כרבי", "מאיר", "ורב", "הונא", "אמר", "מנהג", "כר\"מ", "ורבי", "יוחנן", "אמר", "נהגו", "העם", "כרבי", "מאיר:"]

abbrev strength (p : Person) : Option Nat := if p = «rav» then some 3 else if p = «rav-huna» then some 2 else if p = «rabbi-yochanan-b-napacha» then some 1 else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rabbi-meir» then decide ((words.drop 6).take 3 = ["כרבי", "מאיר", "ורב"]) else
  if p = «rav-huna» then decide ((words.drop 8).take 2 = ["ורב", "הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 7 = ["הלכה", "כרבי", "מאיר", "ורב", "הונא", "אמר", "מנהג"]) ∧
    (strength «rav» = some 3 ∧ strength «rav-huna» = some 2 ∧ strength «rabbi-yochanan-b-napacha» = some 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 7 = ["ורבי", "יוחנן", "אמר", "נהגו", "העם", "כרבי", "מאיר:"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HalakhaCustomOrPractice
