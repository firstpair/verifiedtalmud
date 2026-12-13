import VerifiedTalmud.Catalog

namespace Talmud.SafekeepingWrit
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 14:1:5.
MODELING: Zeira and Ila identify inability to preserve the document as the obstacle. Model the family-assistance and lucid-interval answers under that account. Neither is a general finding of capacity. -/

def route (p : Person) (family : Prop) (lucid : Prop) :=
 (p=«rav-zera» ∧ (family ∨ lucid)) ∨ (p=«rabbi-ila-jerusalem» ∧ (family ∨ lucid))

theorem contrast (family : Prop) (lucid : Prop) : ¬route «rav-zera» family lucid ∧ ¬route «rabbi-ila-jerusalem» family lucid ↔ ¬family ∧ ¬lucid := by
  have ne : «rav-zera» ≠ «rabbi-ila-jerusalem» := by decide
  unfold route; grind

theorem intersection (family : Prop) (lucid : Prop) : route «rav-zera» family lucid ∧ ¬route «rabbi-ila-jerusalem» False lucid ↔ family ∧ ¬lucid := by
  have ne : «rav-zera» ≠ «rabbi-ila-jerusalem» := by decide
  unfold route; grind

end Talmud.SafekeepingWrit
