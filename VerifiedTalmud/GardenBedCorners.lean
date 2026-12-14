import VerifiedTalmud.Catalog
/-! 85a:4. Count one corner at each end of two opposite sides. The answer from the school of Rav is that the corners are filled. -/
namespace Talmud.GardenBedCorners
open Catalog

def words : List String := ["אמר", "רב", "ערוגה", "בחורבה", "שנינו", "והאיכא", "מקום", "קרנות", "אמרי", "בי", "רב", "משמיה", "דרב", "בממלא", "את", "הקרנות", "וליזרע", "מאבראי", "ולא", "לימלי", "מגואי"]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (sides perSide corners : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 3 = ["והאיכא", "מקום", "קרנות"]) ∧
    (sides = 2 → perSide = 2 → corners = sides + perSide → corners = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (corners filled : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 13).take 3 = ["בממלא", "את", "הקרנות"]) ∧
    (corners = 4 → filled = 4 → corners - filled = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GardenBedCorners
