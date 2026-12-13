import VerifiedTalmud.Catalog

namespace Talmud.TileCapacity
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:4:1.
MODELING: Treat tile width and load as separate integral requirements for the crossbeam. Repairs can increase strength without changing width. Test only the anonymous opinion and Judah. -/

def fits (p : Option Person) (w s t l : Nat) := t≤w ∧ (p=some «rabbi-yehudah-b-ilai» ∨ l≤s)

theorem gap (w s t l : Nat) :
    (fits (some «rabbi-yehudah-b-ilai») w s t l ∧ ¬fits none w s t l) ↔ t≤w ∧ s<l := by
  unfold fits
  grind

theorem repair (w s t l n : Nat) :
    fits none w (s+n) t l ↔ fits (some «rabbi-yehudah-b-ilai») w s t l ∧ l-s≤n := by
  simp [fits]
  omega

theorem allWidths (s t l : Nat) :
    (∀ w, fits (some «rabbi-yehudah-b-ilai») w s t l → fits none w s t l) ↔ l≤s := by
  unfold fits
  constructor
  · intro h
    specialize h t
    grind
  · grind

end Talmud.TileCapacity
