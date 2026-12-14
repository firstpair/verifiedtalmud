import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 95a:10-11. Rav limits the reported permission to carcass status while Levi allows eating.
MODEL: Track the scope of the two readings, assuming eligibility for consumption rules out carcass status but the converse need not follow.
-/
namespace Talmud.FoundPiecesPermissions
open Catalog

def test (v : Person) (c e : Prop) := (e → c) ∧ (v=«rav» ∧ c ∨ v=«levi-b-sisi» ∧ e)

theorem criterion (c e : Prop) :
    test «rav» c e ∧ ¬test «levi-b-sisi» c e ↔ c ∧ ¬e := by
  simp [test,«rav»,«levi-b-sisi»] at * <;> grind

theorem boundary (c e : Prop) (q : test «levi-b-sisi» c e) :
    test «rav» c (¬e) ∧ ¬test «levi-b-sisi» c (¬e) := by
  simp [test,«rav»,«levi-b-sisi»] at * <;> grind

end Talmud.FoundPiecesPermissions
