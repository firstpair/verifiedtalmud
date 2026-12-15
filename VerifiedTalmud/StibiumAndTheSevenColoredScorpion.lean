import VerifiedTalmud.Catalog
/-! 69a:1. The numbers are the portions of stibium and of dried scorpion. Two portions of stibium are ground with one of scorpion, three portions in all. The numbers are brushfuls per eye and the eyes treated. Three brushfuls in each eye, no more, or the eye bursts. -/
namespace Talmud.StibiumAndTheSevenColoredScorpion
open Catalog

def words : List String := ["לברוקתי", "ליתי", "עקרבא", "דשב", "חומרי", "ונייבשיה", "בטולא", "ונישחוק", "תרתי", "מנתא", "כוחלא", "וחדא", "מנתא", "מיניה", "ולימלי", "תלתא", "מכחלי", "בהאי", "עינא", "ותלתא", "מכחלי", "בהאי", "עינא", "טפי", "לא", "לימלי", "דאי", "לא", "פקע", "עיניה"]

abbrev totalPortions (stibium scorpion : Nat) : Nat := stibium + scorpion
abbrev brushesSafe (perEye eyes : Nat) : Bool := decide (perEye ≤ 3) && decide (eyes ≤ 2)

theorem textualCase  :
    ((words.drop 7).take 7 = ["ונישחוק", "תרתי", "מנתא", "כוחלא", "וחדא", "מנתא", "מיניה"]) ∧
    (totalPortions 2 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 3 = ["טפי", "לא", "לימלי"]) ∧
    (brushesSafe 3 2 = true ∧ brushesSafe 4 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StibiumAndTheSevenColoredScorpion
