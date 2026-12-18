import VerifiedTalmud.Catalog
/-! 29b:9. The flag says whether that portion is the one read; as Rabbi Tavi explains, offerings are written there. Shekels for the sockets, not offerings. -/
namespace Talmud.WhichPortionForShekalim
open Catalog

def words : List String := ["בשלמא", "למ\"ד", "צו", "את", "בני", "ישראל", "משום", "דכתיבי", "קרבנות", "התם", "כדר'", "טבי", "אלא", "למ\"ד", "כי", "תשא", "קרבנות", "מי", "כתיבי", "שקלים", "לאדנים", "כתיבי"]

abbrev offeringsWritten2275 (commandPortion : Bool) := commandPortion

def inPassage (p : Person) : Bool :=
  if p = «rebbi-tebi» then decide ((words.drop 10).take 2 = ["כדר'", "טבי"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-tebi» = true ∧
     (words.drop 6).take 4 = ["משום", "דכתיבי", "קרבנות", "התם"]) ∧
    (offeringsWritten2275 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-tebi» = true ∧
     (words.drop 12).take 10 = ["אלא", "למ\"ד", "כי", "תשא", "קרבנות", "מי", "כתיבי", "שקלים", "לאדנים", "כתיבי"]) ∧
    (offeringsWritten2275 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichPortionForShekalim
