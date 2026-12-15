import VerifiedTalmud.Catalog
/-! 27b:13. The mishna: the evening prayer has no fixed time; hours are counted from nightfall. If it only meant the whole night, the mishna should have said so; read that way every hour of the night is equal. -/
namespace Talmud.EveningPrayerNotFixed
open Catalog

def words : List String := ["תפלת", "הערב", "אין", "לה", "קבע:", "מאי", "אין", "לה", "קבע", "אילימא", "דאי", "בעי", "מצלי", "כוליה", "ליליא", "ליתני", "תפלת", "הערב", "כל", "הלילה", "אלא", "מאי", "אין", "לה", "קבע"]

abbrev validTime (hour : Nat) (wholeNight : Bool) : Bool := wholeNight && decide (hour < 12)

theorem textualCase  :
    ((words.drop 5).take 5 = ["מאי", "אין", "לה", "קבע", "אילימא"]) ∧
    (validTime 11 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["ליתני", "תפלת", "הערב", "כל", "הלילה"]) ∧
    (validTime 3 true = validTime 11 true ∧ validTime 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EveningPrayerNotFixed
