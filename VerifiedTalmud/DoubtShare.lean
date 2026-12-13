import VerifiedTalmud.Catalog

namespace Talmud.DoubtShare
open Catalog

/- SOURCE: Yevamot 38b:9–12.
MODELING: Abaye tests Rabbah’s principle against Beit Shammai’s division in the disputed inheritance. Use an evenly divisible disputed estate and no undisputed balances. -/

def doubtShare (p : Person) (estate : Nat) (creditor : Nat) (heirs : Nat) := p=abaye ∧ (estate=creditor+heirs ∧ creditor=heirs)

theorem criterion (estate : Nat) (creditor : Nat) (heirs : Nat) (h : doubtShare abaye estate creditor heirs) : 0<creditor ↔ 0<estate := by
  unfold doubtShare at *
  grind

theorem consequence (estate : Nat) (creditor : Nat) (heirs : Nat) (h : doubtShare abaye estate creditor heirs) : estate-heirs=creditor ∧ estate=2*creditor := by
  unfold doubtShare at *
  grind

end Talmud.DoubtShare
