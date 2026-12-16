import VerifiedTalmud.Catalog
/-! 23a:1. True denotes sunlight. The repeated attempts described on 22b continued as the Sages sought shade and then sunlight again. The original position is restored despite two changes. In the continuation the trouble involved becomes the subject of another question to the petitioner. -/
namespace Talmud.FromSunToShadeAndBack
open Catalog

def words : List String := ["והוו", "מצטערי", "רבנן", "משימשא", "לטולא", "ומטולא", "לשימשא"]

abbrev change750 (sun : Bool) := !sun
abbrev trip750 (s : Bool) := [s, change750 s, change750 (change750 s)]

theorem textualCase  :
    ((words.drop 0).take 7 = ["והוו", "מצטערי", "רבנן", "משימשא", "לטולא", "ומטולא", "לשימשא"]) ∧
    (trip750 true = [true,false,true]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 3).take 4 = ["משימשא", "לטולא", "ומטולא", "לשימשא"]) ∧
    (change750 (change750 s) = s ∧ change750 s ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FromSunToShadeAndBack
