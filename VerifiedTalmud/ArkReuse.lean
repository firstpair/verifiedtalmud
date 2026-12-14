import VerifiedTalmud.Catalog

namespace Talmud.ArkReuse
open Catalog

/- SOURCE: Megillah 26b:11.
MODELING: Use a nondecrease test for Rava's paired examples of maintaining rank versus demotion. Restrict to this rank criterion. -/

def allowed (p : Person) (original : Nat) (target : Nat) := p=rava ∧ original≤target

theorem noIndirectDemotion (original : Nat) (intermediate : Nat) (target : Nat) : allowed rava original intermediate → allowed rava intermediate target → allowed rava original target := by
  unfold allowed at *
  grind

theorem reversibility (original : Nat) (target : Nat) : allowed rava original target ∧ allowed rava target original ↔ original=target := by
  unfold allowed at *
  grind

end Talmud.ArkReuse
