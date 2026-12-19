import VerifiedTalmud.Catalog
/-! 17b:1. Pit to wall. Distance. -/
namespace Talmud.BeganWithPitEndedWithWall
open Catalog

def words : List String := ["גמ׳", "פתח", "בבור", "ומסיים", "בכותל", "(ליתני", "אלא", "אם", "כן", "הרחיק", "מבורו", "של", "חבירו", "ג\"ט)"]

abbrev asked5270 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["פתח", "בבור", "ומסיים", "בכותל"]) ∧
    (asked5270 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["אלא", "אם", "כן", "הרחיק", "מבורו", "של", "חבירו"]) ∧
    (asked5270 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeganWithPitEndedWithWall
