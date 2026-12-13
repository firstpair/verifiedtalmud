import VerifiedTalmud.Catalog

namespace Talmud.PlacentalDescription
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 3:4:4.
MODELING: Read the general handbreadth floor alongside Rabban Shimon ben Gamliel’s three descriptive markers, without comparing the first tanna’s imagery. Hebrew retains Shimon omitted in English. -/

def qualifies (p : Person) (length : Nat) (unit : Nat) (shape : Prop) (swelling : Prop) (hollow : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ shape ∧ swelling ∧ hollow ∧ unit≤length

theorem criticalLength (length : Nat) (unit : Nat) (shape : Prop) (swelling : Prop) (hollow : Prop) : ¬qualifies «rabban-shimon-b-gamliel-(ii)» length unit shape swelling hollow ∧ qualifies «rabban-shimon-b-gamliel-(ii)» (length+1) unit shape swelling hollow ↔ length+1=unit ∧ shape ∧ swelling ∧ hollow := by
  unfold qualifies at *
  grind

theorem lengthInsufficient (length : Nat) (unit : Nat) (shape : Prop) (swelling : Prop) : ¬qualifies «rabban-shimon-b-gamliel-(ii)» length unit shape swelling False := by
  unfold qualifies at *
  grind

end Talmud.PlacentalDescription
