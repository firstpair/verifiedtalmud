import VerifiedTalmud.Catalog

namespace Talmud.AssembledPanel
open Catalog

/- SOURCE: Nedarim 8b:2.
MODELING: Ashi requires that the panel already be assembled for the husband to act as agent. Apply this as an eligibility test with the other requirements present. -/

def assembledPanel (p : Person) (formed : Nat) (request : Nat) (ended : Nat) := p=«rav-ashi» ∧ (formed≤request ∧ request<ended)

theorem criterion (formed : Nat) (request : Nat) (ended : Nat) (h : assembledPanel «rav-ashi» formed request ended) : ¬assembledPanel «rav-ashi» formed (request+1) ended ↔ request+1=ended := by
  unfold assembledPanel at *
  grind

theorem consequence (formed : Nat) (request : Nat) (ended : Nat) (a b : Nat) (h : assembledPanel «rav-ashi» formed request ended) (k : assembledPanel «rav-ashi» formed b ended) (q : request≤a ∧ a≤b) : assembledPanel «rav-ashi» formed a ended := by
  unfold assembledPanel at *
  grind

end Talmud.AssembledPanel
