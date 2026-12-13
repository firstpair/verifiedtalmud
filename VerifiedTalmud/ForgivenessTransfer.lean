import VerifiedTalmud.Catalog

namespace Talmud.ForgivenessTransfer
open Catalog

/- SOURCE: Bava Kamma 109a:9.
MODELING: Test the two a fortiori transfers in Sheshet's objection. Each variable denotes effective forgiveness. -/

def galilean (p : Person) (self : Prop) (others : Prop) := p=«rav-sheshet» ∧ (self → others)

def akivan (p : Person) (self : Prop) (others : Prop) := p=«rav-sheshet» ∧ (¬others → ¬self)

theorem commonCore (self : Prop) (others : Prop) : galilean «rav-sheshet» self others ↔ akivan «rav-sheshet» self others := by
  unfold galilean akivan at *
  grind

theorem mixedPattern (self : Prop) (others : Prop) : ¬(self ↔ others) → (galilean «rav-sheshet» self others ∧ akivan «rav-sheshet» self others ↔ ¬self ∧ others) := by
  unfold galilean akivan at *
  grind

end Talmud.ForgivenessTransfer
