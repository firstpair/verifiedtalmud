import VerifiedTalmud.Catalog

namespace Talmud.HarvestTradeoff
open Catalog

/- SOURCE: Menachot 64b:1.
MODELING: Compare two bundles versus one larger bundle in the Gemara’s restriction on applying Ishmael’s rationale. Model strict savings in both yield taken and harvest acts. -/

def harvestTradeoff (p : Person) (small : Nat) (large : Nat) (acts : Nat) (other : Nat) := p=«rabbi-yishmael-b-elisha» ∧ (2*small<large ∧ acts<other)

theorem criterion (small : Nat) (large : Nat) (acts : Nat) (other : Nat) (h : other≤acts) : ¬harvestTradeoff «rabbi-yishmael-b-elisha» small large acts other := by
  unfold harvestTradeoff at *
  grind

theorem consequence (small : Nat) (acts : Nat) (other : Nat) : harvestTradeoff «rabbi-yishmael-b-elisha» small (2*small+1) acts other ↔ acts<other := by
  unfold harvestTradeoff at *
  grind

end Talmud.HarvestTradeoff
