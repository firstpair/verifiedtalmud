import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 61a:5-6. The proposal made to Abaye that bowing generalizes to honorable worship faces a redundant exclusion.
MODEL: Test the proposed noncustomary case. Let h indicate honor and e inclusion in an independent exclusion. The flag t applies the added verse. The objection concerns inferential scope only.
-/
namespace Talmud.BowingRedundantExclusion
open Catalog

def test (v : Person) (t h e : Prop) := v=«abaye» ∧ (h ∧ ¬(t ∧ e))

theorem criterion (h e : Prop) :
    test «abaye» False h e ∧ ¬test «abaye» True h e ↔ h ∧ e := by
  simp [test] at * <;> grind

theorem boundary (t e : Prop) :
    ¬test «abaye» t False e ∧ (test «abaye» t True e ↔ ¬t ∨ ¬e) := by
  simp [test] at * <;> grind

end Talmud.BowingRedundantExclusion
