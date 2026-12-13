import VerifiedTalmud.Catalog

namespace Talmud.LentilExtension
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 6:10:1–2.
MODELING: Use two objects only, lentils and the prepared ashishim. A true flag denotes the latter. Assume the named product itself is covered by its vow. The preparation report identifies the product and supplies no general rule for derivatives. -/

def covered (yose : Option Person) (vow item : Bool) :=
  vow=item ∨ (yose=none ∧ vow=false ∧ item=true)

theorem split (v i : Bool) :
    (covered none v i ∧ ¬covered (some «rabbi-yose-b-chalafta») v i) ↔
    v=false ∧ i=true := by
  cases v <;> cases i <;> simp [covered]

theorem intersection (v i : Bool) :
    covered (some «rabbi-yose-b-chalafta») v i ↔ covered none v i ∧ covered none i v := by
  cases v <;> cases i <;> simp [covered]

theorem transitive (p : Option Person) (x y z : Bool)
    (a : covered p x y) (b : covered p y z) : covered p x z := by
  unfold covered at *
  grind

end Talmud.LentilExtension
