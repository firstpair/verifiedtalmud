import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 43a:6. Rabbi Shimon ben Elazar specifies marks between joints. The accompanying gesture locates them on the neck.
MODEL: Compare an unrestricted reading of joints with the neck restriction, distinguishing matching marks by location.
-/
namespace Talmud.DragonJointLocation
open Catalog

def test (v : Person) (neck other : Nat) (restricted : Prop) := v=«rabbi-shimon-b-elazar» ∧ 0<neck+other ∧ (restricted → 0<neck)

theorem criterion (n o : Nat) :
    test «rabbi-shimon-b-elazar» n o False ∧ ¬test «rabbi-shimon-b-elazar» n o True ↔ n=0 ∧ 0<o := by
  simp [test] at * <;> grind

theorem boundary (n o k : Nat) (h : k≤o) :
    test «rabbi-shimon-b-elazar» (n+k) (o-k) True ∧ ¬test «rabbi-shimon-b-elazar» n o True ↔ n=0 ∧ 0<k := by
  simp [test] at * <;> grind

end Talmud.DragonJointLocation
