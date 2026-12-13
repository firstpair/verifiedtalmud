import VerifiedTalmud.Catalog

namespace Talmud.IndirectHavdala
open Catalog

/- SOURCE: Pesachim 104b:2–3.
MODELING: Ulla’s havdala was heard by Abaye, who told Isaac. Model direct access as zero prior intermediaries and a relay as adding one, without resolving the meaning of the rebuke. -/

def indirectHavdala (p : Person) (hearer : Nat) (recipient : Nat) (father : Nat) := p=«ulla» ∧ (recipient=hearer+1 ∧ father=recipient+1)

theorem criterion (hearer : Nat) (recipient : Nat) (father : Nat) (h : indirectHavdala «ulla» hearer recipient father) : father=hearer+2 := by
  unfold indirectHavdala at *
  grind

theorem consequence (hearer : Nat) (recipient : Nat) (father : Nat) (h : indirectHavdala «ulla» hearer recipient father) : hearer=0 ↔ father=2 := by
  unfold indirectHavdala at *
  grind

end Talmud.IndirectHavdala
