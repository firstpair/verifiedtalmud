import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33b:1–2. A true flag marks a beating with a fixed limit. The objection separates it from the unlimited beating in Rav’s statement. A true flag marks the reading of a life taken literally, attributed to the Rabbis. Rabbi reads monetary payment. -/
namespace Talmud.BoundedAndUnboundedBlows
open Catalog

def paragraph1 : List String := ["דלמא", "מלקות", "חמור", "דאמר", "רב", "אילמלי", "נגדוה", "לחנניה", "מישאל", "ועזריה", "פלחו", "לצלמא", "א\"ל", "רב", "סמא", "בריה", "דרב", "אסי", "לרב", "אשי", "ואמרי", "לה", "רב", "סמא", "בריה", "דרב", "אשי", "לרב", "אשי", "ולא", "שני", "לך", "בין", "הכאה", "שיש", "לה", "קצבה", "להכאה", "שאין", "לה", "קצבה"]
def paragraph2 : List String := ["מתקיף", "לה", "רב", "יעקב", "מנהר", "פקוד", "הניחא", "לרבנן", "דאמרי", "נפש", "ממש", "אלא", "לרבי", "דאמר", "ממון", "מאי", "איכא", "למימר"]

def words : List String := paragraph1 ++ paragraph2
abbrev withstood (bounded : Bool) := bounded
abbrev literal (rabbis : Bool) := rabbis

def inPassage (p : Person) : Bool :=
  if p = «rav-sama-b-rav-ashi» then decide ((words.drop 23).take 4 = ["סמא", "בריה", "דרב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 18).take 2 = ["לרב", "אשי"]) else
  if p = «rav» then decide ((words.drop 3).take 2 = ["דאמר", "רב"]) else
  if p = «chananiah-mishael-and-azariah» then decide ((words.drop 7).take 3 = ["לחנניה", "מישאל", "ועזריה"]) else
  if p = «rabi» then decide ((words.drop 52).take 2 = ["אלא", "לרבי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-sama-b-rav-ashi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 32).take 9 = ["בין", "הכאה", "שיש", "לה", "קצבה", "להכאה", "שאין", "לה", "קצבה"]) ∧
    (withstood b = false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-sama-b-rav-ashi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 47).take 9 = ["הניחא", "לרבנן", "דאמרי", "נפש", "ממש", "אלא", "לרבי", "דאמר", "ממון"]) ∧
    (literal a ≠ literal b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BoundedAndUnboundedBlows
