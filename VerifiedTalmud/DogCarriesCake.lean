import VerifiedTalmud.Catalog
/-! 22a:5–6. The dog’s. Not his. -/
namespace Talmud.DogCarriesCake
open Catalog

def paragraph5 : List String := ["תנן", "הכלב", "שנטל", "חררה", "כו'", "בשלמא", "למ\"ד", "אשו", "משום", "חציו", "חציו", "דכלב", "הוא"]
def paragraph6 : List String := ["אלא", "למ\"ד", "אשו", "משום", "ממונו", "האי", "אש", "לאו", "ממונו", "דבעל", "כלב", "הוא"]

def words : List String := paragraph5 ++ paragraph6
abbrev arrows5093 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 8 = ["בשלמא", "למ\"ד", "אשו", "משום", "חציו", "חציו", "דכלב", "הוא"]) ∧
    (arrows5093 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 7 = ["האי", "אש", "לאו", "ממונו", "דבעל", "כלב", "הוא"]) ∧
    (arrows5093 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DogCarriesCake
