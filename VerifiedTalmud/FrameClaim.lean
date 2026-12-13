import VerifiedTalmud.Catalog

namespace Talmud.FrameClaim
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 3:8:1.
MODELING: Model whether the opening admits a head by a threshold parameter in arbitrary positive units. Judah’s frame exception is independent of this test. No numerical size is supplied in the text. -/

def established (p : Person) (width threshold : Nat) (frame : Prop) :=
  threshold ≤ width ∨ (p = «rabbi-yehudah-b-ilai» ∧ frame)

theorem exception (w h : Nat) (f : Prop) :
    (established «rabbi-yehudah-b-ilai» w h f ∧ ¬h ≤ w) ↔ f ∧ w < h := by
  unfold established
  grind

theorem growth (w h k : Nat) (f : Prop) :
    (¬established «rabbi-yehudah-b-ilai» w h f ∧
      established «rabbi-yehudah-b-ilai» (w+k) h f) ↔ ¬f ∧ w < h ∧ h-w ≤ k := by
  unfold established
  grind

theorem recover (h t : Nat) (f : Prop) :
    (∀ w, established «rabbi-yehudah-b-ilai» w h f ↔
      established «rabbi-yehudah-b-ilai» w t f) ↔ f ∨ h = t := by
  constructor
  · intro k
    have := k h
    have := k t
    unfold established at *
    grind
  · unfold established
    grind

end Talmud.FrameClaim
