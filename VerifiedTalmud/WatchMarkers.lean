import VerifiedTalmud.Catalog
/-! 3a:5–9. Scale the twelve seasonal hours of the night by taking its start as zero. Compare the two placements of the markers, without choosing between them. -/
namespace Talmud.WatchMarkers
open Catalog

def watches (who : Person) (n len : Nat) := who = «rabbi-eliezer-b-hyrcanus» ∧ n = 3 ∧ n * len = 12
def markers (len : Nat) (ends : Bool) : List Nat :=
  if ends then [len, 2*len, 3*len] else [len, len + len/2, 2*len]

theorem duration {n l : Nat} (h : watches «rabbi-eliezer-b-hyrcanus» n l) : l = 4 := by
  obtain ⟨_,rfl,h⟩ := h
  omega

theorem comparison {n l : Nat} (h : watches «rabbi-eliezer-b-hyrcanus» n l) :
    markers l false = [4,6,8] ∧ markers l true = [4,8,12] := by
  rw [duration h]
  decide

theorem middle {n l : Nat} (h : watches «rabbi-eliezer-b-hyrcanus» n l) (e : Bool) :
    6 ∈ markers l e ↔ e = false := by
  rw [duration h]
  cases e <;> decide

end Talmud.WatchMarkers
