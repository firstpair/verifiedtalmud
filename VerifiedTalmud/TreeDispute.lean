import VerifiedTalmud.Catalog

namespace Talmud.TreeDispute
open Catalog

/- SOURCE: Avodah Zarah 48a:7.
MODELING: Use Ashi’s rival allocation of disagreement. Treat the initial proposal as disagreement on growth, with no claim about the trunk. -/

def initial (newSplit : Prop) := newSplit

def alternative (p : Person) (trunkSplit : Prop) (bothBanGrowth : Prop) := p=«rav-ashi» ∧ bothBanGrowth ∧ trunkSplit

def consistent (newSplit : Prop) (bothBanGrowth : Prop) := bothBanGrowth → ¬newSplit

theorem exclusiveSolutions (newSplit : Prop) (trunkSplit : Prop) (bothBanGrowth : Prop) : consistent newSplit bothBanGrowth → alternative «rav-ashi» trunkSplit bothBanGrowth → ¬initial newSplit := by
  unfold initial alternative consistent at *
  grind

theorem insufficientData (trunkSplit : Prop) : trunkSplit → consistent True False ∧ alternative «rav-ashi» trunkSplit True ∧ consistent False True ∧ initial True := by
  unfold initial alternative consistent at *
  grind

end Talmud.TreeDispute
