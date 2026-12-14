import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27b:6–7. The first flag marks a person who misused the wood by burning it, the second consecrated matter whose ash must be buried. Misuse alone would release the ash. Rami bar Ḥama speaks of a fire that broke out by itself, so no one misused; Rav Shemaya speaks of items that must be buried, such as the ash of the altar. -/
namespace Talmud.AshOfConsecratedWoodForbiddenForever
open Catalog

def paragraph6 : List String := ["וכל", "היכא", "דמעל", "המסיק", "נפקי", "לחולין", "והא", "תניא", "כל", "הנשרפין", "אפרן", "מותר", "חוץ", "מעצי", "אשירה", "ואפר", "הקדש", "לעולם", "אסור"]
def paragraph7 : List String := ["אמר", "רמי", "בר", "חמא", "כגון", "שנפלה", "דליקה", "מאיליה", "בעצי", "הקדש", "דליכא", "אינש", "דנמעול", "רב", "שמעי'", "אמר", "באותן", "שטעונין", "גניזה", "דתניא", "(ויקרא", "ו,", "ג)", "ושמו", "בנחת", "ושמו", "כולו", "ושמו", "שלא", "יפזר:"]

def words : List String := paragraph6 ++ paragraph7
abbrev releasedByMisuse (someoneMisused requiresBurial : Bool) : Bool := someoneMisused && !requiresBurial

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 19).take 5 = ["אמר", "רמי", "בר", "חמא", "כגון"]) else
  if p = «rav-shemaya» then decide ((words.drop 32).take 3 = ["רב", "שמעי'", "אמר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-shemaya» = true ∧
     (words.drop 15).take 4 = ["ואפר", "הקדש", "לעולם", "אסור"]) ∧
    (releasedByMisuse true false = true ∧ releasedByMisuse m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-shemaya» = true ∧
     (words.drop 24).take 5 = ["שנפלה", "דליקה", "מאיליה", "בעצי", "הקדש"]) ∧
    (releasedByMisuse false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AshOfConsecratedWoodForbiddenForever
