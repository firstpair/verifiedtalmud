import VerifiedTalmud.Catalog
/-! 59b:1. Measure the projection and one handbreadth in the same subdivisions. Distinguish the householder’s acquired right from the courtyard owner’s protest. Isolate this clause alone and exhibit two assignments consistent with it at equality. -/
namespace Talmud.TheSubHandbreadthProjection
open Catalog

def words : List String := ["ויכול", "למחות", "פחות", "מטפח", "אין", "לו", "חזקה", "ואין", "יכול", "למחות:"]

abbrev compatible (width unit : Nat) (privilege protest : Bool) := width < unit → privilege = false ∧ protest = false

theorem textualCase (w u : Nat) (p q : Bool) :
    ((words.drop 2).take 8 = ["פחות", "מטפח", "אין", "לו", "חזקה", "ואין", "יכול", "למחות:"]) ∧
    (w < u → compatible w u p q → p = false ∧ q = false) := by
  refine ⟨by decide, ?_⟩
  intro small h; exact h small

theorem consequence (u : Nat) :
    ((words.drop 2).take 5 = ["פחות", "מטפח", "אין", "לו", "חזקה"]) ∧
    (compatible u u true true ∧ compatible u u false false) := by
  refine ⟨by decide, ?_⟩
  simp [compatible]

end Talmud.TheSubHandbreadthProjection
