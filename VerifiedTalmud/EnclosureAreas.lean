import VerifiedTalmud.Catalog

namespace Talmud.EnclosureAreas
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 2:3:1.
MODELING: Use integer subdivisions of a bet seah. Apply Judah’s proposed limit to the disputed enclosure types. The reply’s broader permission is conditioned on adequate extra boards. Compare only the area component. -/

def within (p : Person) (unit area : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ area ≤ 2*unit
def reply (unit area : Nat) (garden adequate : Prop) :=
  area ≤ 2*unit ∨ (¬garden ∧ adequate)

theorem disputed (u a : Nat) (g k : Prop) :
    (reply u a g k ∧ ¬within «rabbi-yehudah-b-ilai» u a)
    ↔ 2*u < a ∧ ¬g ∧ k := by
  unfold reply within
  grind

theorem increase (u a k : Nat) (h : within «rabbi-yehudah-b-ilai» u a) :
    within «rabbi-yehudah-b-ilai» u (a+k) ↔ k ≤ 2*u-a := by
  simp [within] at *
  <;> omega

theorem unbounded (u : Nat) (g k : Prop) :
    (∀ n, ∃ a > n, reply u a g k ∧ ¬within «rabbi-yehudah-b-ilai» u a)
      ↔ ¬g ∧ k := by
  constructor
  · intro f
    obtain ⟨a,_,h⟩ := f 0
    exact ((disputed _ _ _ _).mp h).2
  · intro h n
    exact ⟨n+2*u+1,by omega,(disputed _ _ _ _).mpr ⟨by omega,h⟩⟩

end Talmud.EnclosureAreas
