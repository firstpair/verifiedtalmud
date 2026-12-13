import VerifiedTalmud.Catalog

namespace Talmud.EggCountBoundary
open Catalog

/- SOURCE: Chullin 98a:9.
MODELING: Rav Shemen bar Abba transmits the ruling of the patriarchal house through several intermediaries. Read sixty and sixty-one as totals including one forbidden egg, as in the English. Assume a monotone count threshold. Neither the identity of the elder nor applicability to other mixtures follows. -/

def fits (p : Person) (total : Nat) := p=«rav-shemen-bar-abba» ∧ 60<total ∧ total≤61

theorem excludingTheOneEgg (total : Nat) (good : Nat) : fits «rav-shemen-bar-abba» total → (total≤good+1 ↔ 60≤good) := by
  unfold fits at *
  grind

theorem minimumTopUp (total : Nat) (extra : Nat) (good : Nat) : fits «rav-shemen-bar-abba» total → good<60 → (total≤good+extra+1 ↔ 60-good≤extra) := by
  unfold fits at *
  grind

end Talmud.EggCountBoundary
