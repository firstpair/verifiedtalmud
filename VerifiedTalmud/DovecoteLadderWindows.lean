import VerifiedTalmud.Catalog
/-! 9a:4. False denotes tilting between windows in the same dovecote. True denotes carrying between dovecotes. The House of Hillel extends permission to carrying between dovecotes. Both names refer to schools here. -/
namespace Talmud.DovecoteLadderWindows
open Catalog

def words : List String := ["מתני׳", "בית", "שמאי", "אומרים", "אין", "מוליכין", "את", "הסולם", "משובך", "לשובך", "אבל", "מטהו", "מחלון", "לחלון", "ובית", "הלל", "מתירין:"]

abbrev move523 (hillel betweenLofts : Bool) := hillel || !betweenLofts

theorem textualCase (b : Bool) :
    ((words.drop 1).take 13 = ["בית", "שמאי", "אומרים", "אין", "מוליכין", "את", "הסולם", "משובך", "לשובך", "אבל", "מטהו", "מחלון", "לחלון"]) ∧
    (move523 false b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 14).take 3 = ["ובית", "הלל", "מתירין:"]) ∧
    (move523 true b ≠ move523 false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DovecoteLadderWindows
