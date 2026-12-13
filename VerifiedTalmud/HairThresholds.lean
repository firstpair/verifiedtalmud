import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:3:7. Ila distinguishes one, two and three hairs for different consequences. A later challenge distinguishes the number of prohibitions from the quantity.
MODEL: compare the three numerical cutoffs on the same scale, not necessarily a single act.
-/
namespace Talmud.HairThresholds
open Catalog

def cutoffs (v : Person) (n : Nat) (first second third : Prop) :=
  v = «rabbi-ila-jerusalem» ∧ (first ↔ 1≤n) ∧ (second ↔ 2≤n) ∧ (third ↔ 3≤n)

theorem realizable (a b c : Prop) :
    (∃ n, cutoffs «rabbi-ila-jerusalem» n a b c) ↔
      (c → b) ∧ (b → a) := by
  constructor
  · rintro ⟨n,_,h,k,t⟩
    grind
  · intro h
    by_cases x : c
    · exact ⟨3,by simp [cutoffs,x]; grind⟩
    by_cases y : b
    · exact ⟨2,by simp [cutoffs,x,y]; grind⟩
    by_cases z : a
    · exact ⟨1,by simp [cutoffs,x,y,z]⟩
    · exact ⟨0,by simp [cutoffs,x,y,z]⟩

theorem resolution (n m : Nat) (a b c : Prop)
    (h : cutoffs «rabbi-ila-jerusalem» n a b c)
    (k : cutoffs «rabbi-ila-jerusalem» m a b c) :
    min n 3=min m 3 ∧ (n≠m → c) := by
  unfold cutoffs at *
  grind

end Talmud.HairThresholds
