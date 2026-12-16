import VerifiedTalmud.Catalog
/-! 65a:11. The earlier mishna on this page specifies twenty cubits. Coordinates measure distance along the direction examined. The new grave at the boundary becomes the origin of another twenty cubits. -/
namespace Talmud.RenewingTheSearchFromTheNewGrave
open Catalog

def words : List String := ["בודק", "הימנו:"]

abbrev limit743 (start : Nat) := start + 20

theorem textualCase (x : Nat) :
    ((words.drop 0).take 2 = ["בודק", "הימנו:"]) ∧
    (limit743 x - x = 20 ∧ x < limit743 x) := by
  refine ⟨by decide, ?_⟩
  unfold limit743
  omega

theorem consequence (x y : Nat) :
    ((words.drop 0).take 2 = ["בודק", "הימנו:"]) ∧
    (y = limit743 x → limit743 y = x + 40) := by
  refine ⟨by decide, ?_⟩
  unfold limit743
  omega

end Talmud.RenewingTheSearchFromTheNewGrave
