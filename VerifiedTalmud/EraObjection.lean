import VerifiedTalmud.Catalog

namespace Talmud.EraObjection
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:1:2.
MODELING: Hoshaia questions the temporal inference and Abin points to changed conditions. Test an analogy that requires continuity. -/

def proposed (later : Prop) (current : Prop) := later → current

def qualified (p : Person) (later : Prop) (current : Prop) (changed : Prop) := p=«rabbi-abun-jerusalem» ∧ (later → ¬changed → current)

theorem contestedInference (later : Prop) (current : Prop) (changed : Prop) : qualified «rabbi-abun-jerusalem» later current changed ∧ ¬proposed later current ↔ later ∧ ¬current ∧ changed := by
  unfold proposed qualified at *
  grind

theorem noAutomaticReversal (changed : Prop) : changed → qualified «rabbi-abun-jerusalem» True True changed ∧ qualified «rabbi-abun-jerusalem» True False changed := by
  unfold qualified at *
  grind

end Talmud.EraObjection
