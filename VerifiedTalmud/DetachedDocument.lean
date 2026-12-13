import VerifiedTalmud.Catalog

namespace Talmud.DetachedDocument
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 2:4:1.
MODELING: Model one irreversible detachment and ordered writing, signing and delivery. At a shared tick detachment occurs first. Restrict attention to after-the-fact validity under this condition, with other requirements met. -/

def accepts (p : Person) (detach write sign : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ detach ≤ write ∧ detach ≤ sign
def base (detach sign : Nat) := detach ≤ sign

theorem earliest (d w s : Nat) (ordered : w ≤ s) :
    accepts «rabbi-yehudah-b-ilai» d w s ↔ d ≤ w := by
  simp [accepts]
  <;> omega

theorem window (d w s : Nat) :
    (base d s ∧ ¬ accepts «rabbi-yehudah-b-ilai» d w s) ↔ w < d ∧ d ≤ s := by
  simp [accepts,base]
  <;> omega

theorem possible (w s : Nat) :
    (∃ d, base d s ∧ ¬ accepts «rabbi-yehudah-b-ilai» d w s) ↔ w < s := by
  simp only [window]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨s,h,Nat.le_refl _⟩

end Talmud.DetachedDocument
