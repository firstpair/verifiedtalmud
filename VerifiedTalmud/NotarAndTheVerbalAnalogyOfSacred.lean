import VerifiedTalmud.Catalog
/-! 28b:5–6. The first flag marks eating notar, the second an intent to eat the offering outside its area. The analogy of sacred and sacred applies karet to notar. The flags are as before. Intent to eat outside the designated area carries no karet. -/
namespace Talmud.NotarAndTheVerbalAnalogyOfSacred
open Catalog

def paragraph5 : List String := ["אלא", "אמר", "רבי", "יוחנן", "תני", "זבדי", "בר", "לוי", "אתיא", "קודש", "קודש", "כתיב", "הכא", "(ויקרא", "יט,", "ח)", "את", "קדש", "ה'", "חילל", "ונכרתה", "וכתיב", "התם", "(שמות", "כט,", "לד)", "ושרפת", "את", "הנותר", "באש", "וגו'", "מה", "להלן", "נותר", "אף", "כאן", "נותר"]
def paragraph6 : List String := ["ומיעט", "רחמנא", "גבי", "נותר", "ואוכליו", "עונו", "ישא", "למעוטי", "חוץ", "למקומו", "מכרת"]

def words : List String := paragraph5 ++ paragraph6
abbrev karet (notar outsidePlace : Bool) : Bool := notar && !outsidePlace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["רבי", "יוחנן"]) else
  if p = «zavdi-b-levi» then decide ((words.drop 5).take 3 = ["זבדי", "בר", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «zavdi-b-levi» = true ∧
     (words.drop 8).take 3 = ["אתיא", "קודש", "קודש"]) ∧
    (karet true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «zavdi-b-levi» = true ∧
     (words.drop 41).take 7 = ["ואוכליו", "עונו", "ישא", "למעוטי", "חוץ", "למקומו", "מכרת"]) ∧
    (karet n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NotarAndTheVerbalAnalogyOfSacred
