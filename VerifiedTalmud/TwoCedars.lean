import VerifiedTalmud.Catalog
/-! 56b:1. Tied by rope. Split in two. -/
namespace Talmud.TwoCedars
open Catalog

def words : List String := ["שיראי", "דמלכא", "כפיתו", "תרין", "ארזי", "בחבלא", "אסור", "חד", "כרעיה", "לחד", "ארזא", "וחד", "כרעיה", "לחד", "ארזא", "ושרו", "לחבלא", "עד", "דאצטליק", "רישיה", "אזל", "כל", "חד", "וחד", "וקם", "אדוכתיה", "ואצטליק", "ונפל", "בתרין"]

abbrev pieces3581 : Nat := 2

theorem textualCase  :
    ((words.drop 2).take 4 = ["כפיתו", "תרין", "ארזי", "בחבלא"]) ∧
    (pieces3581 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 2 = ["ונפל", "בתרין"]) ∧
    (pieces3581 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoCedars
