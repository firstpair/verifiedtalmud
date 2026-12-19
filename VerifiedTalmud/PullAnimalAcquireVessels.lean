import VerifiedTalmud.Catalog
/-! 9b:3. Asked. Asked. -/
namespace Talmud.PullAnimalAcquireVessels
open Catalog

def words : List String := ["לקנות", "מי", "אמר", "ליה", "קני", "אלא", "משוך", "בהמה", "זו", "וקני", "כלים", "שעליה", "מהו", "מי", "מהניא", "משיכה", "דבהמה", "לאקנויי", "כלים", "או", "לא"]

abbrev asked5142 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 7 = ["משוך", "בהמה", "זו", "וקני", "כלים", "שעליה", "מהו"]) ∧
    (asked5142 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 8 = ["מי", "מהניא", "משיכה", "דבהמה", "לאקנויי", "כלים", "או", "לא"]) ∧
    (asked5142 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PullAnimalAcquireVessels
