import VerifiedTalmud.Catalog
/-! 73a:5–6. The objection requires the forbidden component to enter a permitted base. Reversing the two roles changes whether the cited case tests that claim. The incoming liquid remains wine and the receiving liquid remains water. Their permitted and forbidden descriptions exchange places. -/
namespace Talmud.ReversingTheDirectionOfTheWineMixtures
open Catalog

def paragraph5 : List String := ["תנן", "יין", "נסך", "אסור", "ואוסר", "בכל", "שהוא", "מאי", "לאו", "דקא", "נפיל", "איסורא", "לגו", "התירא", "לא", "דקא", "נפיל", "התירא", "לגו", "איסורא"]
def paragraph6 : List String := ["ת\"ש", "יין", "במים", "בנותן", "טעם", "מאי", "לאו", "דקא", "נפיל", "חמרא", "דאיסורא", "למיא", "דהתירא", "לא", "דקא", "נפיל", "חמרא", "דהתירא", "למיא", "דאיסורא"]

def words : List String := paragraph5 ++ paragraph6
abbrev challenged123 (incomingForbidden baseForbidden : Bool) := incomingForbidden && !baseForbidden

theorem textualCase  :
    ((words.drop 7).take 7 = ["מאי", "לאו", "דקא", "נפיל", "איסורא", "לגו", "התירא"] ∧
     (words.drop 14).take 6 = ["לא", "דקא", "נפיל", "התירא", "לגו", "איסורא"]) ∧
    (challenged123 true false = true ∧ challenged123 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["יין", "במים", "בנותן", "טעם"] ∧
     (words.drop 29).take 4 = ["חמרא", "דאיסורא", "למיא", "דהתירא"] ∧
     (words.drop 36).take 4 = ["חמרא", "דהתירא", "למיא", "דאיסורא"]) ∧
    ((paragraph6.drop 9).take 4 = ["חמרא","דאיסורא","למיא","דהתירא"] ∧ paragraph6.drop 16 = ["חמרא","דהתירא","למיא","דאיסורא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReversingTheDirectionOfTheWineMixtures
