import VerifiedTalmud.Catalog
/-! 57a:3–6. No. Derive. -/
namespace Talmud.PlacesDeriveFromEachOther
open Catalog

def paragraph3 : List String := ["האי", "הימנו", "ודבר", "אחר", "הוא", "ולא", "הוי", "היקש"]
def paragraph4 : List String := ["הניחא", "למאן", "דאמר", "לא", "הוי", "היקש", "אלא", "למאן", "דאמר", "הוי", "היקש", "מאי", "איכא", "למימר"]
def paragraph5 : List String := ["מקומות", "הוא", "דגמרי", "מהדדי"]
def paragraph6 : List String := ["אי", "בעית", "אימא", "חוץ", "מבפנים", "בחדא", "זימנא", "גמר"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev derive5061 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["האי", "הימנו", "ודבר", "אחר", "הוא", "ולא", "הוי", "היקש"]) ∧
    (derive5061 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 4 = ["מקומות", "הוא", "דגמרי", "מהדדי"]) ∧
    (derive5061 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlacesDeriveFromEachOther
