import VerifiedTalmud.CouchVows

namespace Talmud.UpperRoomVows
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 7:4:1.
MODELING: Compare the parallel pairs of terms in Jerusalem Nedarim 7:4 and 7:5. True denotes upper room here and couch in the imported model. The Sages extend each general term to the narrower item, without reversing that inclusion. -/

def room (p : Option Person) (term upstairs : Bool) :=
  if term then upstairs=true else (upstairs=false ∨ p=none)

theorem correspondence (p : Option Person) (t i : Bool) :
    room p t i ↔ CouchVows.covered p t i := by
  cases t <;> cases i <;> simp [room,CouchVows.covered]

theorem extension (t i : Bool) :
    (room none t i ∧ ¬room (some «rabbi-meir») t i) ↔ t=false ∧ i=true := by
  rw [correspondence,correspondence]
  exact CouchVows.strict t i

theorem symmetricPart (t i : Bool) :
    room (some «rabbi-meir») t i ↔ room none t i ∧ room none i t := by
  simp only [correspondence]
  exact CouchVows.bothWays t i

end Talmud.UpperRoomVows
