import VerifiedTalmud.Catalog
/-! 113b:16. Rav Yitzhak bar Bisna is the initial subject. Rabbi Pedat follows the words for coming before someone. The intervening account locates the loss on Shabbat. The only word after the speech formula here is the imperative to go. The rest of the instruction lies beyond this paragraph. -/
namespace Talmud.TheMissingKeysAndTheVisitToPedat
open Catalog

def words : List String := ["רב", "יצחק", "בר", "ביסנא", "אירכסו", "ליה", "מפתחי", "דבי", "מדרשא", "ברשות", "הרבים", "בשבתא", "אתא", "לקמיה", "דרבי", "פדת", "אמר", "ליה", "זיל"]

abbrev visitor107 := words.take 4
abbrev destination107 := (words.drop 14).take 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-bisna» then decide ((words.drop 0).take 4 = ["רב", "יצחק", "בר", "ביסנא"]) else
  if p = «rabbi-pedat» then decide ((words.drop 14).take 2 = ["דרבי", "פדת"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-bisna» = true ∧
     inPassage «rabbi-pedat» = true ∧
     (words.drop 0).take 4 = ["רב", "יצחק", "בר", "ביסנא"] ∧
     (words.drop 6).take 6 = ["מפתחי", "דבי", "מדרשא", "ברשות", "הרבים", "בשבתא"] ∧
     (words.drop 12).take 4 = ["אתא", "לקמיה", "דרבי", "פדת"]) ∧
    (visitor107.length = 4 ∧ (words.drop 12).take 4 = (words.drop 12).take 2 ++ destination107) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-bisna» = true ∧
     inPassage «rabbi-pedat» = true ∧
     (words.drop 14).take 5 = ["דרבי", "פדת", "אמר", "ליה", "זיל"]) ∧
    (words.drop (14 + destination107.length + 2) = [words.getLast!] ∧ words.length = 19) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMissingKeysAndTheVisitToPedat
