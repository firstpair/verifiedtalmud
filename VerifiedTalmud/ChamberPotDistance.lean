import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 25b:16-17. Two readings distribute Rabban Shimon ben Gamliel’s four-cubit condition differently between the front and back of a bed.
MODEL: Compare the alternatives before resolution and omit removal or placement underneath.
-/
namespace Talmud.ChamberPotDistance
open Catalog

def test (v : Person) (strict behind : Prop) (distance : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (¬strict ∧ (behind ∨ 4≤distance) ∨ strict ∧ behind ∧ 4≤distance)

theorem criterion (b : Prop) (d : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» False b d ∧ ¬test «rabban-shimon-b-gamliel-(ii)» True b d ↔ (b ↔ d<4) := by
  simp [test] at * <;> grind

theorem boundary (b : Prop) (d : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» False b d ∧ test «rabban-shimon-b-gamliel-(ii)» True b d ↔ b ∧ 4≤d := by
  simp [test] at * <;> grind

end Talmud.ChamberPotDistance
