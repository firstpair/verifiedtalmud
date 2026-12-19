import VerifiedTalmud.Catalog
/-! 66b:16–17. Money. Penitents. -/
namespace Talmud.BeamForPenitents
open Catalog

def paragraph16 : List String := ["והרי", "מריש", "דאיכא", "שינוי", "השם", "דמעיקרא", "כשורא", "והשתא", "טללא", "ותנן", "על", "המריש", "הגזול", "שבנאו", "בבירה", "שנוטל", "דמיו", "מפני", "תקנת", "השבים"]
def paragraph17 : List String := ["טעמא", "מפני", "תקנת", "השבים"]

def words : List String := paragraph16 ++ paragraph17
abbrev money5094 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 6 = ["המריש", "הגזול", "שבנאו", "בבירה", "שנוטל", "דמיו"]) ∧
    (money5094 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["טעמא", "מפני", "תקנת", "השבים"]) ∧
    (money5094 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeamForPenitents
