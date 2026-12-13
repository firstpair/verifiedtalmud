import VerifiedTalmud.Catalog

namespace Talmud.WarningBridge
open Catalog
set_option autoImplicit false

def bridge (p : Person) (w h s : Prop) := p=«rav-ashi» ∧ (w ∧ h ∧ s)

theorem objections (w h s : Prop) (a : w) : (¬bridge «rav-ashi» w h s ↔ ¬h ∨ ¬s) := by
  unfold bridge at *
  grind

theorem reply (w h s : Prop) (a : w) (x : ¬bridge «rav-ashi» w True s) : ¬s ∧ ¬bridge «rav-ashi» w h s := by
  unfold bridge at *
  grind

end Talmud.WarningBridge
