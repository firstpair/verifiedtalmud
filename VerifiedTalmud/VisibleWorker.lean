import VerifiedTalmud.Catalog

namespace Talmud.VisibleWorker
open Catalog

/- SOURCE: Berakhot 62a:10–14.
MODELING: Ashi reads Isi’s open-field rule as compatible with seeing the worker but not private exposure. Contrast the literal invisibility test with the simultaneous supervision condition in the cited objection. -/

def privacy (p : Person) (worker exposed : Prop) :=
 ¬worker ∨ (p=«rav-ashi» ∧ ¬exposed)

theorem joint (w e : Prop) : w ∧ privacy «rav-ashi» w e ↔ w ∧ ¬e := by
  unfold privacy at *
  grind

theorem counterexample (w e : Prop) (h : w) (k : privacy «rav-ashi» w e) : ¬(¬w ∨ e) := by
  unfold privacy at *
  grind

end Talmud.VisibleWorker
