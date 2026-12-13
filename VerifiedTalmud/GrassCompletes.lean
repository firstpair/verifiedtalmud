import VerifiedTalmud.Catalog

namespace Talmud.GrassCompletes
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 7:4:2.
MODELING: Use equal volume units in Yose ben Hanina’s directional combination. Grasses supplement a straw measure, never the reverse. -/

def supplement (p : Person) (grass : Nat) (straw : Nat) (strawLimit : Nat) := p=«rabbi-yose-b-chanina» ∧ strawLimit≤grass+straw

def reverseTest (grass : Nat) (grassLimit : Nat) := grassLimit≤grass

theorem nonreciprocity (grass : Nat) (straw : Nat) (grassLimit : Nat) (strawLimit : Nat) : grassLimit=strawLimit → (supplement «rabbi-yose-b-chanina» grass straw strawLimit ∧ ¬reverseTest grass grassLimit ↔ grass<grassLimit ∧ grassLimit≤straw+grass) := by
  unfold supplement reverseTest at *
  grind

theorem necessarySupplement (grass : Nat) (straw : Nat) (strawLimit : Nat) : straw<strawLimit → (supplement «rabbi-yose-b-chanina» grass straw strawLimit ↔ strawLimit-straw≤grass) := by
  unfold supplement at *
  grind

end Talmud.GrassCompletes
