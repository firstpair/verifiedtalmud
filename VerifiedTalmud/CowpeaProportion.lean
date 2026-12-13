import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 30b:14-15. Yose ben Kippar reports Shimon Shezuri’s separate-year rule and mixing procedure.
MODEL: Ideal proportional sampling of old and new seed. Use one tenth for a single tithe, without asserting physical uniformity from mixing.
-/
namespace Talmud.CowpeaProportion
open Catalog

def proper (v : Person) (old newCrop a b : Nat) :=
  v=«rabbi-shimon-shezuri» ∧ 10*a=old ∧ 10*b=newCrop

theorem sufficiency (o n a b : Nat) (h : 10*(a+b)=o+n) :
    proper «rabbi-shimon-shezuri» o n a b ↔ 10*a=o := by
  simp [proper]; omega

theorem counter (a b : Nat) (h : 0<b) :
    ∃ u w, u+w=a+b ∧ ¬proper «rabbi-shimon-shezuri» (10*a) (10*b) u w := by
  exact ⟨a+1,b-1,by omega,by simp [proper]; omega⟩

end Talmud.CowpeaProportion
