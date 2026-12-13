import VerifiedTalmud.Catalog

namespace Talmud.DelayedOfferings
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 2:4:4.
MODELING: An illustrative model with only two causes of postponement. Distinguish the school linked to a reading from actual permission on a given day. -/

def joined (p : Person) (hillel bothLate : Prop) :=
  p = «rabbi-shimon-b-lakish» ∧ (hillel ↔ bothLate)
def delay (reporter deceased : Person) (mourning forbidden late : Prop) :=
  reporter = «rebbi-yose-b-rebbu-abun» ∧ deceased = «king-david» ∧
  (late ↔ forbidden ∨ mourning)

theorem twoCauses (b m f l : Prop) (r : joined «rabbi-shimon-b-lakish» b l)
    (d : delay «rebbi-yose-b-rebbu-abun» «king-david» m f l) :
    b ↔ f ∨ m := by
  exact r.2.trans d.2.2

theorem obscured (f : Prop) :
    joined «rabbi-shimon-b-lakish» True True ∧
    delay «rebbi-yose-b-rebbu-abun» «king-david» True f True := by
  simp [joined, delay]

theorem conditional (m f : Prop)
    (d : delay «rebbi-yose-b-rebbu-abun» «king-david» m f True) (a : ¬ m) : f := by
  exact (d.2.2.mp trivial).resolve_right a

end Talmud.DelayedOfferings
