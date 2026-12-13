import VerifiedTalmud.Catalog

namespace Talmud.AspectBound
open Catalog
set_option autoImplicit false

/- Compare the shape condition alone on integral dimensions with length ≥ width. -/
def within (speaker : Person) (w l : Nat) :=
  speaker = «rabbi-yose-b-chalafta» ∧ l ≤ 2*w

theorem exact_gap (w l : Nat) (h : w ≤ l) :
    (within «rabbi-yose-b-chalafta» w l ∧ ¬ l ≤ w) ↔
    1 ≤ l-w ∧ l-w ≤ w := by
  simp [within]
  omega

theorem one_more (w : Nat) (h : 0 < w) :
    within «rabbi-yose-b-chalafta» w (w+1) ∧
    ¬ within «rabbi-yose-b-chalafta» w (2*w+1) := by
  simp [within]
  omega

end Talmud.AspectBound
