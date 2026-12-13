import VerifiedTalmud.Catalog

namespace Talmud.AdditionalFood
open Catalog

/- SOURCE: Berakhot 42a:5–6.
MODELING: Rava replies that he still relied on the host’s table. Compare that reply with relying on table removal alone, without attributing an answer about this host to Pappa. -/

def additionalFood (p : Person) (removed : Prop) (relies : Prop) := p=rava ∧ (removed ∧ ¬relies)

theorem criterion (removed : Prop) (relies : Prop) : removed ∧ ¬additionalFood rava removed relies ↔ removed ∧ relies := by
  unfold additionalFood at *
  grind

theorem consequence (removed : Prop) (relies : Prop) (other : Prop) (h : removed) : (additionalFood rava removed relies ↔ additionalFood rava removed other) ↔ (relies ↔ other) := by
  unfold additionalFood at *
  grind

end Talmud.AdditionalFood
