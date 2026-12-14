import VerifiedTalmud.Catalog
/-! 157a:6–8. Kind 1 is a husband’s nullification and kind 2 a request to a sage; reading 1 allows nullification even when it is not needed for Shabbat, reading 2 does not. It allows nullification for the purpose of Shabbat only, which is reading 2. Rav Pappa is linked as the head of the school named. -/
namespace Talmud.NullifyingVowsForShabbat
open Catalog

def paragraph6 : List String := ["גמ׳", "איבעיא", "להו", "הפרה", "בין", "לצורך", "ובין", "שלא", "לצורך", "ושאלה", "לצורך", "אין", "שלא", "לצורך", "לא", "ומשום", "הכי", "קפלגינהו", "מהדדי"]
def paragraph7 : List String := ["או", "דילמא", "הפרה", "נמי", "לצורך", "אין", "שלא", "לצורך", "לא", "והא", "דקא", "פליג", "להו", "מהדדי", "משום", "דהפרה", "אין", "צריך", "ב\"ד", "ושאלה", "צריכה", "ב\"ד"]
def paragraph8 : List String := ["ת\"ש", "דתני", "זוטי", "דבי", "רב", "פפא", "מפירין", "נדרים", "בשבת", "לצורך", "השבת", "לצורך", "השבת", "אין", "שלא", "לצורך", "השבת", "לא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev permitted (kind reading : Nat) (forShabbat : Bool) := forShabbat || (kind == 1 && reading == 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 45).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 12 = ["הפרה", "בין", "לצורך", "ובין", "שלא", "לצורך", "ושאלה", "לצורך", "אין", "שלא", "לצורך", "לא"] ∧
     (words.drop 19).take 9 = ["או", "דילמא", "הפרה", "נמי", "לצורך", "אין", "שלא", "לצורך", "לא"]) ∧
    (permitted 1 1 false = true ∧ permitted 1 2 false = false ∧ permitted 2 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 47).take 5 = ["מפירין", "נדרים", "בשבת", "לצורך", "השבת"]) ∧
    (permitted 1 2 s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NullifyingVowsForShabbat
