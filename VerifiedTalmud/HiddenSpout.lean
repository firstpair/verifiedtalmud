import VerifiedTalmud.Catalog

namespace Talmud.HiddenSpout
open Catalog
set_option autoImplicit false

def privacy (p : Person) (h a : Prop) := p=«rav» ∧ ¬a ∨ p=«bar-kappara» ∧ (h → a)

theorem conflict (h a : Prop) (x : privacy «rav» h a) (y : privacy «bar-kappara» h a) : ¬h := by
  have distinct : «rav» ≠ «bar-kappara» := by decide
  unfold privacy at *
  grind

theorem agreement (h : Prop) : (privacy «rav» h False ∧ privacy «bar-kappara» h False) ↔ ¬h := by
  have distinct : «rav» ≠ «bar-kappara» := by decide
  unfold privacy at *
  grind

end Talmud.HiddenSpout
