import VerifiedTalmud.Catalog
/-! 15a:10. Record only the two adjacent-year transitions mentioned. None marks cases outside these two examples. -/
namespace Talmud.EtrogAcrossTwoYearBoundaries
open Catalog

def words : List String := ["ורב", "המנונא", "אמר", "בת", "ששית", "שנכנסת", "לשביעית", "לעולם", "ששית", "ובת", "שביעית", "הנכנסת", "לשמינית", "לעולם", "שביעית"]

abbrev assigned (origin picked : Nat) := if (origin = 6 ∨ origin = 7) ∧ picked = origin + 1 then some origin else none

theorem textualCase  :
    ((words.drop 3).take 6 = ["בת", "ששית", "שנכנסת", "לשביעית", "לעולם", "ששית"] ∧
     (words.drop 9).take 6 = ["ובת", "שביעית", "הנכנסת", "לשמינית", "לעולם", "שביעית"]) ∧
    (assigned 6 7 = some 6 ∧ assigned 7 8 = some 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o p : Nat) :
    ((words.drop 9).take 6 = ["ובת", "שביעית", "הנכנסת", "לשמינית", "לעולם", "שביעית"]) ∧
    (assigned o p = some 7 ↔ o = 7 ∧ p = 8) := by
  refine ⟨by decide, ?_⟩
  unfold assigned; split <;> simp <;> omega

end Talmud.EtrogAcrossTwoYearBoundaries
