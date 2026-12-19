import VerifiedTalmud.Catalog
/-! 68b:13. Sorcerer. On treasure. -/
namespace Talmud.SorcererAboveTreasure
open Catalog

def words : List String := ["מ\"ט", "כי", "חזיתיה", "לההוא", "קסמא", "דהוה", "קסים", "אחיכת", "אמר", "ליה", "דהוה", "יתיב", "אבי", "גזא", "דמלכא", "לקסום", "מאי", "דאיכא", "תותיה"]

abbrev laughed5046 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["כי", "חזיתיה", "לההוא", "קסמא", "דהוה", "קסים", "אחיכת"]) ∧
    (laughed5046 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["דהוה", "יתיב", "אבי", "גזא", "דמלכא"]) ∧
    (laughed5046 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SorcererAboveTreasure
