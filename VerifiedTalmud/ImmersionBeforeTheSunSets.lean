import VerifiedTalmud.Catalog
/-! 90b:12. For the case where only sunset remains, the first coordinate permits offering on his behalf. The second records completed purification. Sunset comes independently. With immersion complete, its arrival changes only the purification coordinate. -/
namespace Talmud.ImmersionBeforeTheSunSets
open Catalog

def words : List String := ["לא", "דטביל", "אי", "טביל", "מאי", "קמ\"ל", "הא", "קמ\"ל", "דאע\"ג", "דמחוסר", "הערב", "השמש", "קמ\"ל", "דשמשא", "ממילא", "ערבא"]

abbrev ready (immersed sunset : Bool) := (immersed, immersed && sunset)

theorem textualCase  :
    ((words.drop 0).take 2 = ["לא", "דטביל"] ∧
     (words.drop 8).take 4 = ["דאע\"ג", "דמחוסר", "הערב", "השמש"]) ∧
    (ready true false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 13).take 3 = ["דשמשא", "ממילא", "ערבא"]) ∧
    (ready true s = (true,s)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ImmersionBeforeTheSunSets
