import VerifiedTalmud.Catalog
/-! Jerusalem Horayot 1:5:2. Reconstruct the stated test case
in the two reports of Resh Lakish. Restrict to acceptance followed by
possible rejection, varying the time at which acceptance is assessed. -/
namespace Talmud.RescindedAcceptance
open Catalog

def peers (accepted laterRejected : Prop) := accepted ∧ ¬laterRejected
def account (p : Person) (accepted : Prop) := p = «rav-zera» ∧ accepted
theorem wedge (a r : Prop) : account «rav-zera» a ∧ ¬peers a r ↔ a ∧ r := by
  unfold account peers
  grind
theorem consensus (a r : Prop) : (account «rav-zera» a ↔ peers a r) ↔ (a → ¬r) := by
  unfold account peers
  grind
theorem persists (a r : Prop) (h : peers a r) : account «rav-zera» a := ⟨rfl,h.1⟩
theorem difference (r : Prop) : ¬peers True r ∧ account «rav-zera» True ↔ r := by
  simp [peers,account]

end Talmud.RescindedAcceptance
