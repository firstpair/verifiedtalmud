import VerifiedTalmud.Catalog

namespace Talmud.ProceedsOfAdvantage
open Catalog

/- SOURCE: Bava Kamma 89a:4–5.
MODELING: In Rava's ruling on the sale of the contract advantage, account for the proceeds and their yield separately. Assume only the spouses share this yield and no deductions. -/

def proceeds (p : Person) (amount : Nat) (gain : Nat) (wifeTotal : Nat) (husbandGain : Nat) := p=rava ∧ wifeTotal+husbandGain=amount+gain ∧ husbandGain=0

theorem increment (amount : Nat) (gain : Nat) (wifeTotal : Nat) (husbandGain : Nat) : proceeds rava amount gain wifeTotal husbandGain → (amount<wifeTotal ↔ 0<gain) := by
  unfold proceeds at *
  grind

theorem noDiversion (amount : Nat) (gain : Nat) : proceeds rava amount gain amount gain ↔ gain=0 := by
  unfold proceeds at *
  grind

end Talmud.ProceedsOfAdvantage
