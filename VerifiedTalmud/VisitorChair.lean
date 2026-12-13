import VerifiedTalmud.Catalog

namespace Talmud.VisitorChair
open Catalog
set_option autoImplicit false

def visitor (p : Person) (h e c : Prop) := p=«rabban-yochanan-b-zakkai» ∧ (h ∧ (c ↔ e))

theorem competing (h e c : Prop) (x : visitor «rabban-yochanan-b-zakkai» h e c) (h1 : ¬e) : ¬c ∧ ¬(h ↔ e) := by
  unfold visitor at *
  grind

theorem variant (h e c : Prop) (x : visitor «rabban-yochanan-b-zakkai» h e c) : (visitor «rabban-yochanan-b-zakkai» h (¬e) (¬c) ∧ ¬visitor «rabban-yochanan-b-zakkai» h (¬e) c) ∧ (c → h ∧ e) := by
  unfold visitor at *
  grind

end Talmud.VisitorChair
