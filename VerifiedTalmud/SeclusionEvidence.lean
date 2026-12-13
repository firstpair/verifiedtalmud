import VerifiedTalmud.Catalog

namespace Talmud.SeclusionEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 6:1:2.
MODELING: Test Zeira’s reconciliation by keeping actual seclusion and changing only required evidence. Weak denotes the additional lower standard. -/

def ordinary (p : Person) (warned : Prop) (secluded : Prop) (strong : Prop) := p=«rabbi-yannai» ∧ warned ∧ secluded ∧ strong

def reading (p : Person) (warned : Prop) (secluded : Prop) (strong : Prop) (weak : Prop) := p=«rav-zera» ∧ warned ∧ secluded ∧ (strong ∨ weak)

theorem witnessConcession (warned : Prop) (secluded : Prop) (strong : Prop) (weak : Prop) : reading «rav-zera» warned secluded strong weak ∧ ¬ordinary «rabbi-yannai» warned secluded strong ↔ warned ∧ secluded ∧ weak ∧ ¬strong := by
  unfold ordinary reading at *
  grind

theorem noFactualWaiver (warned : Prop) (secluded : Prop) (strong : Prop) (weak : Prop) : strong → weak → (reading «rav-zera» warned secluded strong weak ↔ warned ∧ secluded) := by
  unfold reading at *
  grind

end Talmud.SeclusionEvidence
