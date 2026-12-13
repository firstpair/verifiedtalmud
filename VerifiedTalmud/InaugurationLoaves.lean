import VerifiedTalmud.Catalog

namespace Talmud.InaugurationLoaves
open Catalog

/- SOURCE: Menachot 78a:7–9.
MODELING: Distinguish the proposed unique reading of the oil phrase reported by Rav Hisda from the analogy between anointing and inauguration. Transfer denotes acceptance of that analogy. -/

def first (p : Person) (oilUnique : Prop) (scalded : Prop) := p=«rav-chisda» ∧ (oilUnique → scalded)

def second (anointing : Prop) (transfer : Prop) (scalded : Prop) := anointing ∧ transfer → scalded

theorem independentSupport (oilUnique : Prop) (anointing : Prop) (transfer : Prop) (scalded : Prop) : ¬oilUnique → anointing → transfer → second anointing transfer scalded → scalded ∧ first «rav-chisda» oilUnique scalded := by
  unfold first second at *
  grind

theorem costOfDenial (oilUnique : Prop) (anointing : Prop) (transfer : Prop) (scalded : Prop) : first «rav-chisda» oilUnique scalded → second anointing transfer scalded → ¬scalded → ¬oilUnique ∧ (¬anointing ∨ ¬transfer) := by
  unfold first second at *
  grind

end Talmud.InaugurationLoaves
