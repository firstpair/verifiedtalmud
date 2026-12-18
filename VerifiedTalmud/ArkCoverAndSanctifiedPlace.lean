import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 27b:17–18. The first flag marks a strict reading of the term, the second the presence of the Ark. In the Second Temple there was no Ark or Ark Cover, so on the strict reading no sprinkling could be performed there. The flags mark the presence of the Ark and a place sanctified for it. The verse speaks of the place dedicated to the holy, so sprinkling toward that place atones even when the Ark is absent. -/
namespace Talmud.ArkCoverAndSanctifiedPlace
open Catalog

def paragraph17 : List String := ["מתקיף", "לה", "רב", "יוסף", "לרבי", "יהודה", "מדאל", "דוקא", "(אל", "נכח)", "נמי", "דוקא", "אלא", "דמקדש", "שני", "דלא", "הוו", "ארון", "וכפורת", "ה\"נ", "דלא", "עביד", "הזאות"]
def paragraph18 : List String := ["אמר", "רבה", "בר", "עולא", "אמר", "קרא", "(ויקרא", "טז,", "לג)", "וכפר", "את", "מקדש", "הקודש", "מקום", "המקודש", "לקודש"]

def words : List String := paragraph17 ++ paragraph18
abbrev possible (strictTarget arkPresent : Bool) := !strictTarget || arkPresent
abbrev atonesAt (arkPresent sanctifiedPlace : Bool) := arkPresent || sanctifiedPlace

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "יוסף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["לרבי", "יהודה"]) else
  if p = «rabbah-bar-ulla» then decide ((words.drop 23).take 4 = ["אמר", "רבה", "בר", "עולא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 13).take 6 = ["דמקדש", "שני", "דלא", "הוו", "ארון", "וכפורת"]) ∧
    (possible true false = false ∧ possible false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 36).take 3 = ["מקום", "המקודש", "לקודש"]) ∧
    (atonesAt false true = true ∧ atonesAt a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ArkCoverAndSanctifiedPlace
