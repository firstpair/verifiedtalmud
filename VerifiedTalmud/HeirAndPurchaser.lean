import VerifiedTalmud.Catalog

namespace Talmud.HeirAndPurchaser
open Catalog

/- SOURCE: Bava Kamma 111b:4–6.
MODELING: Compare two routes around the exemption in Rava's reply, limiting the model to the initial answer without deciding Rabbi's challenge about parental honor. -/

def caseRule (p : Person) (consumed : Prop) (assets : Prop) (liable : Prop) := p=rava ∧ (liable ↔ ¬consumed ∨ assets)

theorem exemptionRequiresBoth (consumed : Prop) (assets : Prop) (liable : Prop) : caseRule rava consumed assets liable → (¬liable ↔ consumed ∧ ¬assets) := by
  unfold caseRule at *
  grind

theorem persistenceOfLiability (consumed : Prop) (assets : Prop) (liable : Prop) : caseRule rava consumed assets liable → liable → (consumed → assets) := by
  unfold caseRule at *
  grind

end Talmud.HeirAndPurchaser
