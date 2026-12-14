import VerifiedTalmud.Catalog
/-! 8a:13–14. Store 0 is fish; the flag marks small fish, whose number one cannot fix in advance, so one may enter during the meal. Stores 1 to 4 are salt and candles, from Rabba bar Rav Huna, and wood and dates, from Rav Pappa; one may enter them during a meal with bread in hand. -/
namespace Talmud.FishAndSaltStoreroomsSearched
open Catalog

def paragraph13 : List String := ["אמר", "רב", "חסדא", "בי", "דגים", "אין", "צריך", "בדיקה", "והתניא", "צריכין", "בדיקה", "לא", "קשיא", "הא", "ברברבי", "הא", "בזוטרי"]
def paragraph14 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "בי", "מילחי", "ובי", "קירי", "צריך", "בדיקה", "אמר", "רב", "פפא", "בי", "ציבי", "ובי", "תמרי", "צריך", "בדיקה"]

def words : List String := paragraph13 ++ paragraph14
abbrev needsSearch (store : Nat) (smallFish : Bool) : Bool := if store == 0 then smallFish else true

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 18).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rav-pappa» then decide ((words.drop 29).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 3).take 5 = ["בי", "דגים", "אין", "צריך", "בדיקה"] ∧
     (words.drop 13).take 4 = ["הא", "ברברבי", "הא", "בזוטרי"]) ∧
    (needsSearch 0 false = false ∧ needsSearch 0 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 22).take 6 = ["בי", "מילחי", "ובי", "קירי", "צריך", "בדיקה"] ∧
     (words.drop 31).take 6 = ["בי", "ציבי", "ובי", "תמרי", "צריך", "בדיקה"]) ∧
    (needsSearch 1 f = true ∧ needsSearch 2 f = true ∧ needsSearch 3 f = true ∧ needsSearch 4 f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FishAndSaltStoreroomsSearched
