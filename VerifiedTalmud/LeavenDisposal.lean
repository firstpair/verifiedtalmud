import VerifiedTalmud.Catalog

namespace Talmud.LeavenDisposal
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:1:1.
MODELING: Consider only post-deadline disposal. Separate Judah’s required form of disposal from the prohibition on deriving benefit. Useful heating is the stated example of benefit. The Sages’ alternative methods are grouped together. -/

def valid (p : Option Person) (burn alternative gain : Prop) :=
  ¬gain ∧ (burn ∨ (p=none ∧ alternative))

theorem gap (b a g : Prop) :
    (valid none b a g ∧ ¬valid (some «rabbi-yehudah-b-ilai») b a g) ↔
    a ∧ ¬b ∧ ¬g := by
  unfold valid
  grind

theorem required (b a g : Prop) :
    (∀ p, valid p b a g) ↔ b ∧ ¬g := by
  constructor
  · intro f
    have h := f (some «rabbi-yehudah-b-ilai»)
    unfold valid at h
    grind
  · unfold valid
    grind

theorem notEnough (a : Prop) :
    valid (some «rabbi-yehudah-b-ilai») True a False ∧
      ¬valid (some «rabbi-yehudah-b-ilai») True a True := by
  simp [valid]

end Talmud.LeavenDisposal
