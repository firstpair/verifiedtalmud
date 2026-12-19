import VerifiedTalmud.Catalog
/-! 24a:1–2. Not. Prohibition. -/
namespace Talmud.MarriedWomanProhibition
open Catalog

def paragraph1 : List String := ["אימא", "לא"]
def paragraph2 : List String := ["ואי", "אשמעינן", "הני", "תרתי", "משום", "דממונא", "אבל", "אשת", "איש", "דאיסורא", "אימא", "לא"]

def words : List String := paragraph1 ++ paragraph2
abbrev needed5610 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אימא", "לא"]) ∧
    (needed5610 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["אבל", "אשת", "איש", "דאיסורא", "אימא", "לא"]) ∧
    (needed5610 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarriedWomanProhibition
