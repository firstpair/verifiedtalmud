import VerifiedTalmud.Catalog
/-! 16b:13. SCOPE Record the generations explicitly covered, without inferring liability for any later generation. -/
namespace Talmud.CollateralLine
open Catalog

def covered (p : Person) (n : Nat) := p = «rabban-shimon-b-gamliel-(ii)» ∧ 1 ≤ n ∧ n ≤ 10

theorem towardFirst (a b : Nat) (h : covered «rabban-shimon-b-gamliel-(ii)» b) (ha : 1 ≤ a) (hb : a ≤ b) :
    covered «rabban-shimon-b-gamliel-(ii)» a := ⟨rfl,ha,Nat.le_trans hb h.2.2⟩

theorem remaining (a : Nat) (h : covered «rabban-shimon-b-gamliel-(ii)» a) (k : Nat) :
    covered «rabban-shimon-b-gamliel-(ii)» (a+k) ↔ k ≤ 10-a := by
  simp [covered] at *; omega

end Talmud.CollateralLine
