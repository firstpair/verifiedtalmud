import VerifiedTalmud.Catalog
/-! 40a:1. Count the sides reached after subtracting obstructed sides from four. Any positive obstruction prevents full coverage. The proposed lodging of one in the other supplies a possible one-side obstruction. It shows a risk without claiming that every pair leavens. -/
namespace Talmud.TheObstructionBetweenTwoGrains
open Catalog

def words : List String := ["תרי", "חיטי", "בהדי", "הדדי", "דילמא", "אזלא", "חדא", "ויתבה", "בציריא", "דחברתה", "ולא", "סליק", "להו", "דיקולא", "דמיא", "מארבע", "רוחתא", "ואתי", "לידי", "חימוץ"]

abbrev reached199 (blocked : Nat) := 4 - blocked

theorem textualCase (n : Nat) :
    ((words.drop 10).take 7 = ["ולא", "סליק", "להו", "דיקולא", "דמיא", "מארבע", "רוחתא"]) ∧
    (reached199 n = 4 ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold reached199
  omega

theorem consequence  :
    ((words.drop 4).take 6 = ["דילמא", "אזלא", "חדא", "ויתבה", "בציריא", "דחברתה"] ∧
     (words.drop 17).take 3 = ["ואתי", "לידי", "חימוץ"]) ∧
    (reached199 0 = 4 ∧ reached199 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheObstructionBetweenTwoGrains
