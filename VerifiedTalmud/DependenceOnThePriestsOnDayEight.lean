import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 90b:18–19. Compare immersion on day seven with a necessary priestly offering on day eight. Assume other conditions met. In the case covered by Rav Shemaya, discard the suggested concern about negligence for purposes of offering the Paschal lamb. -/
namespace Talmud.DependenceOnThePriestsOnDayEight
open Catalog

def paragraph18 : List String := ["לא", "לעולם", "אימא", "לך", "דלא", "טביל", "ואיצטריך", "ס\"ד", "אמינא", "בשביעי", "הוא", "דבידו", "לתקן"]
def paragraph19 : List String := ["אבל", "בשמיני", "דאין", "בידו", "להקריב", "קרבן", "אימא", "פשעי", "ביה", "כהנים", "קמ\"ל", "כדרב", "שמעיה:"]

def words : List String := paragraph18 ++ paragraph19
abbrev personalControl (eighth : Bool) := !eighth
abbrev admit (rely eighth : Bool) := personalControl eighth || rely

def inPassage (p : Person) : Bool :=
  if p = «rav-shemaya» then decide ((words.drop 24).take 2 = ["כדרב", "שמעיה:"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-shemaya» = true ∧
     (words.drop 9).take 4 = ["בשביעי", "הוא", "דבידו", "לתקן"] ∧
     (words.drop 13).take 6 = ["אבל", "בשמיני", "דאין", "בידו", "להקריב", "קרבן"]) ∧
    (admit false e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-shemaya» = true ∧
     (words.drop 19).take 7 = ["אימא", "פשעי", "ביה", "כהנים", "קמ\"ל", "כדרב", "שמעיה:"]) ∧
    (admit true e ≠ admit false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DependenceOnThePriestsOnDayEight
