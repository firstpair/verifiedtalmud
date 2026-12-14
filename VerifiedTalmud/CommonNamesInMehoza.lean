import VerifiedTalmud.Catalog
/-! 115b:11. The first flag records concern that another man of the same name is meant. The collector is written רבא בר אבוה and is taken as Rabba bar Avuha of Meḥoza. Abaye’s reply follows in the next paragraph. -/
namespace Talmud.CommonNamesInMehoza
open Catalog

def words : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דהנהו", "תרי", "שטרי", "דנפקי", "במחוזא", "וכתיב", "בהו", "חבי", "בר", "ננאי", "וננאי", "בר", "חבי", "ואגבי", "בהו", "רבא", "בר", "אבוה", "זוזי", "והא", "חבי", "בר", "ננאי", "וננאי", "בר", "חבי", "במחוזא", "שכיחי", "טובא", "ואביי"]

abbrev collects (concernForNamesakes namesCommon : Bool) := !(concernForNamesakes && namesCommon)
abbrev honoured (concern : Bool) (produced : Nat) : Nat := if concern then 0 else produced

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "מנא"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 20).take 3 = ["רבא", "בר", "אבוה"]) else
  if p = «abaye» then decide ((words.drop 34).take 1 = ["ואביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 3 = ["במחוזא", "שכיחי", "טובא"]) ∧
    (collects c true = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 4 = ["תרי", "שטרי", "דנפקי", "במחוזא"]) ∧
    (honoured false 2 = 2 ∧ honoured true 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CommonNamesInMehoza
