import VerifiedTalmud.Catalog
/-! 82a:1. The flag says whether sin or guilt offerings are mixed in. Not categorical. -/
namespace Talmud.InsideThenOutsideOmitted
open Catalog

def words : List String := ["וניתיב", "לפנים", "והדר", "ניתיב", "לחוץ", "כיון", "דאיכא", "חטאת", "ואשם", "דכי", "נכנס", "דמן", "פסולין", "לא", "פסיקא", "ליה:"]

abbrev categorical3381 (sinOrGuilt : Bool) : Bool := !sinOrGuilt

theorem textualCase  :
    ((words.drop 0).take 5 = ["וניתיב", "לפנים", "והדר", "ניתיב", "לחוץ"]) ∧
    (categorical3381 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 3 = ["לא", "פסיקא", "ליה:"]) ∧
    (categorical3381 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InsideThenOutsideOmitted
