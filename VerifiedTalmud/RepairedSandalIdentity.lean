import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 24a:11-14. Rabbi Yohanan recalls successive repairs to distinguish structural completeness from continuity of the original sandal.
MODEL: Consider only completed repairs of one or both straps. The last flag asks about original treading status rather than the lesser contact status.
-/
namespace Talmud.RepairedSandalIdentity
open Catalog

def test (v : Person) (a b m : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((a ∨ b) ∧ (m ↔ ¬(a ∧ b)))

theorem criterion (a b : Prop) :
    test «rabbi-yochanan-b-napacha» a b True ↔ (a ↔ ¬b) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (q : test «rabbi-yochanan-b-napacha» a b True) :
    (test «rabbi-yochanan-b-napacha» True b False ↔ ¬a) ∧ (test «rabbi-yochanan-b-napacha» a True False ↔ ¬b) := by
  simp [test] at * <;> grind

end Talmud.RepairedSandalIdentity
