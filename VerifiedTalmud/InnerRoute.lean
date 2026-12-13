import VerifiedTalmud.Catalog

namespace Talmud.InnerRoute
open Catalog

/- SOURCE: Zevachim 82b:14–15.
MODELING: Compare proposed witnesses for the need for the inner clause. Abaye proposes a bypass. Rava requires ordinary entry and prior inner intent. This models their examples only. -/

def exampleRoute (p : Person) (ordinary : Prop) (intended : Prop) :=
 (p=abaye ∧ (¬ordinary)) ∨ (p=rava ∧ (ordinary ∧ intended))

theorem contrast (ordinary : Prop) (intended : Prop) : ¬(exampleRoute abaye ordinary intended ∧ exampleRoute rava ordinary intended) := by
  have ne : abaye ≠ rava := by decide
  unfold exampleRoute; grind

theorem intersection (ordinary : Prop) (intended : Prop) : ¬exampleRoute abaye ordinary intended ∧ ¬exampleRoute rava ordinary intended ↔ ordinary ∧ ¬intended := by
  have ne : abaye ≠ rava := by decide
  unfold exampleRoute; grind

end Talmud.InnerRoute
