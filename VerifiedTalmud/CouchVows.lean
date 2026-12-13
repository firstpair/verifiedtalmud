import VerifiedTalmud.Catalog

namespace Talmud.CouchVows
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 7:5:1.
MODELING: Limit vocabulary to bed and couch. True denotes the couch. Assume a vow covers its exact referent. Only the Sages extend the term bed to the couch, and the reverse extension is denied. -/

def covered (p : Option Person) (term item : Bool) :=
  term=item ∨ (p=none ∧ term=false ∧ item=true)

theorem bothWays (x y : Bool) :
    covered (some «rabbi-meir») x y ↔ covered none x y ∧ covered none y x := by
  cases x <;> cases y <;> simp [covered]

theorem strict (x y : Bool) :
    (covered none x y ∧ ¬covered (some «rabbi-meir») x y) ↔ x=false ∧ y=true := by
  cases x <;> cases y <;> simp [covered]

theorem through (p : Option Person) (x y z : Bool) (a : covered p x y) (b : covered p y z) :
    covered p x z := by
  unfold covered at *
  grind

end Talmud.CouchVows
