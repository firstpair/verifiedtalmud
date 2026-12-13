import VerifiedTalmud.Catalog

namespace Talmud.OilAnalogy
open Catalog

/- SOURCE: Menachot 51a:10–11.
MODELING: Ishmael and Shimon reach the same three-log rate by different analogies. Sum independent whole tenth-ephah portions. -/

def supply (p : Person) (n oil : Nat) := (p=«shimon-bar-yochai» ∨ p=«rabbi-yishmael-b-yohanan-b-berokah») ∧ oil=3*n

theorem combine (a b x y : Nat) (h : supply «shimon-bar-yochai» a x) (k : supply «shimon-bar-yochai» b y) : supply «rabbi-yishmael-b-yohanan-b-berokah» (a+b) (x+y) := by
  unfold supply at *
  grind

theorem unique (a b o : Nat) (h : supply «shimon-bar-yochai» a o) (k : supply «rabbi-yishmael-b-yohanan-b-berokah» b o) : a=b := by
  unfold supply at *
  grind

end Talmud.OilAnalogy
