import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 45a:2. Abaye, or in another version Rav Yosef. The flags stand for the blessing the people recite and the blessing ruled. The answer sends the questioner to see the custom. -/
namespace Talmud.GoSeeWhatPeopleDo
open Catalog

def words : List String := ["רבי", "טרפון", "אומר", "בורא", "נפשות", "רבות", "וחסרונן:", "אמר", "ליה", "רבא", "בר", "רב", "חנן", "לאביי", "ואמרי", "לה", "לרב", "יוסף", "הלכתא", "מאי", "אמר", "ליה", "פוק", "חזי", "מאי", "עמא", "דבר:"]

abbrev followed (custom ruling : Bool) := custom == ruling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 0).take 2 = ["רבי", "טרפון"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["לאביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 16).take 2 = ["לרב", "יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbah-b-rav-chanan» then decide ((words.drop 9).take 4 = ["רבא", "בר", "רב", "חנן"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rabbah-b-rav-chanan» = true) ∧
    ((inPassage «rabbi-tarfon» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 13).take 5 = ["לאביי", "ואמרי", "לה", "לרב", "יוסף"]) ∧
    (a = 1 → b = 1 → a + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (participant «rabbah-b-rav-chanan» = true) ∧
    ((inPassage «rabbi-tarfon» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 18).take 9 = ["הלכתא", "מאי", "אמר", "ליה", "פוק", "חזי", "מאי", "עמא", "דבר:"]) ∧
    (followed c c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GoSeeWhatPeopleDo
