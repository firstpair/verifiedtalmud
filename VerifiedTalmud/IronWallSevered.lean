import VerifiedTalmud.Catalog
/-! 32b:7. The flag says whether the Temple stands. Israel and their Father. -/
namespace Talmud.IronWallSevered
open Catalog

def words : List String := ["וא\"ר", "אלעזר", "מיום", "שחרב", "בית", "המקדש", "נפסקה", "חומת", "ברזל", "בין", "ישראל", "לאביהם", "שבשמים", "שנא'", "(יחזקאל", "ד,", "ג)", "ואתה", "קח", "לך", "מחבת", "ברזל", "ונתתה", "אותה", "קיר", "ברזל", "בינך", "ובין", "העיר:"]

abbrev wall3485 (templeStands : Bool) : Bool := templeStands

theorem textualCase  :
    ((words.drop 2).take 7 = ["מיום", "שחרב", "בית", "המקדש", "נפסקה", "חומת", "ברזל"]) ∧
    (wall3485 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["בין", "ישראל", "לאביהם", "שבשמים"]) ∧
    (wall3485 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IronWallSevered
