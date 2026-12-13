import VerifiedTalmud.Catalog

namespace Talmud.DistrictMove
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 13:10:1.
MODELING: The class encodes district and settlement kind together. Assume equal quality permits an otherwise valid move. Use an ordered quality scale for the better and worse distinction. Only the two stated positions are tested. -/

def move (p : Option Person) (d e x y : Nat) :=
  d=e ∧ x≤y ∧ (p=none ∨ x=y)

theorem difference (d e x y : Nat) :
    (move none d e x y ∧ ¬move (some «rabban-shimon-b-gamliel-(ii)») d e x y)
    ↔ d=e ∧ x<y := by
  unfold move
  grind

theorem reversible (d e x y : Nat) :
    move (some «rabban-shimon-b-gamliel-(ii)») d e x y ↔
    move none d e x y ∧ move none e d y x := by
  unfold move
  grind

theorem intermediate (d e f x y z : Nat) (h : move none d e x y)
    (k : move none e f y z) (l : move (some «rabban-shimon-b-gamliel-(ii)») d f x z) :
    move (some «rabban-shimon-b-gamliel-(ii)») d e x y ∧
    move (some «rabban-shimon-b-gamliel-(ii)») e f y z := by
  unfold move at *
  grind

end Talmud.DistrictMove
