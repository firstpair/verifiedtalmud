import VerifiedTalmud.Catalog

namespace Talmud.DowryCreditorEvidence
open Catalog

/- SOURCE: Ketubot 69a:10–11.
MODELING: Model the consequences accepted by Ameimar under his heir view. Rav Ashi's competing creditor analysis permits cash settlement. Treat silence as evidence only if one grants the inference to cash eligibility. -/

def inheritance (heir : Prop) (cash : Prop) (singlePlot : Prop) := heir → ¬cash ∧ ¬singlePlot

def creditor (p : Person) (heir : Prop) (cash : Prop) := p=«rav-ashi» ∧ ¬heir ∧ cash

theorem diagnosticForce (heir : Prop) (cash : Prop) (singlePlot : Prop) : inheritance heir cash singlePlot → cash → creditor «rav-ashi» heir cash := by
  unfold inheritance creditor at *
  grind

theorem asymmetricEvidence (heir : Prop) (cash : Prop) (singlePlot : Prop) : inheritance heir cash singlePlot → singlePlot → ¬cash → ¬heir ∧ ¬creditor «rav-ashi» heir cash := by
  unfold inheritance creditor at *
  grind

end Talmud.DowryCreditorEvidence
