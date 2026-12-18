import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4a:3. Rabbi Abba offers Rav Ashi the reading “its builders” for “its stones.” In the written forms here the final three letters coincide, but the final four do not. Dropping the initial aleph and inserting vav after bet reconstructs the alternate reading while preserving the number of letters. -/
namespace Talmud.StonesAndBuildersReading
open Catalog

def words : List String := ["א\"ל", "רבי", "אבא", "לרב", "אשי", "אתון", "מהתם", "מתניתו", "לה", "אנן", "מהכא", "מתנינן", "לה", "דכתיב", "(דברים", "ח,", "ט)", "ארץ", "אשר", "אבניה", "ברזל", "אל", "תקרי", "אבניה", "אלא", "בוניה", "אמר", "רבינא", "אפ\"ה", "מיבעי", "ליה", "לאיניש", "למילף", "נפשיה", "בניחותא", "שנאמר", "(קהלת", "יא,", "י)", "והסר", "כעס", "מלבך", "וגו'"]

def stones := "אבניה".toList
def builders := "בוניה".toList

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 1).take 2 = ["רבי", "אבא"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 27).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rabbi-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 5 = ["אל", "תקרי", "אבניה", "אלא", "בוניה"]) ∧
    (stones.drop 2 = builders.drop 2 ∧ stones.drop 1 ≠ builders.drop 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rabbi-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 17).take 4 = ["ארץ", "אשר", "אבניה", "ברזל"] ∧
     (words.drop 21).take 5 = ["אל", "תקרי", "אבניה", "אלא", "בוניה"]) ∧
    (builders = ((stones.drop 1).take 1) ++ ('ו' :: stones.drop 2) ∧ builders.length = stones.length)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StonesAndBuildersReading
