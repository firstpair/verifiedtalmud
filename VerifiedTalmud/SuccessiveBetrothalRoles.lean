import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 51b:7. Ben Azzai distinguishes two brothers and one widow from two widows and one brother.
MODEL: Restrict to the two configurations in the report. Track the number of distinct participants in each role and whether the second act takes effect.
-/
namespace Talmud.SuccessiveBetrothalRoles
open Catalog

def test (v : Person) (u : Prop) (b w : Nat) := v=«shimon-b-azzai» ∧ (b+w=3 ∧ 0<b ∧ 0<w ∧ (u ↔ b=2))

theorem criterion (u : Prop) (b w : Nat) (h : test «shimon-b-azzai» u b w) :
    test «shimon-b-azzai» (¬u) w b ∧ ¬test «shimon-b-azzai» u w b := by
  simp [test] at * <;> grind

theorem boundary (u : Prop) (b w : Nat) (h : test «shimon-b-azzai» u b w) :
    (u ↔ w<b) ∧ b≠w := by
  simp [test] at * <;> grind

end Talmud.SuccessiveBetrothalRoles
