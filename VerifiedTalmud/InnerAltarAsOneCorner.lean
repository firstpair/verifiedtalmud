import VerifiedTalmud.Catalog
/-! 59a:4. The flag says whether one follows the first view. The whole inner altar stands for one corner. -/
namespace Talmud.InnerAltarAsOneCorner
open Catalog

def words : List String := ["ואי", "בעית", "אימא", "בהא", "קא", "מיפלגי", "מר", "סבר", "סביב", "דמזבח", "פנימי", "כסביב", "דמזבח", "החיצון", "ומר", "סבר", "כוליה", "מזבח", "פנימי", "במקום", "חדא", "קרן", "דמזבח", "חיצון", "קאי"]

abbrev perimeter2801 (akiva : Bool) : String := if akiva then "like outer" else "one corner"

theorem textualCase  :
    ((words.drop 6).take 8 = ["מר", "סבר", "סביב", "דמזבח", "פנימי", "כסביב", "דמזבח", "החיצון"]) ∧
    (perimeter2801 true = "like outer") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 11 = ["ומר", "סבר", "כוליה", "מזבח", "פנימי", "במקום", "חדא", "קרן", "דמזבח", "חיצון", "קאי"]) ∧
    (perimeter2801 false = "one corner") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InnerAltarAsOneCorner
