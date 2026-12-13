import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 63a:3. Sumakhos gives minima of a quarter, eighth, twelfth and sixteenth for four readings of the requested portion.
MODEL: Use shares in forty-eighths. Combining the four requests is a hypothetical test with disjoint allocations from one cistern.
-/
namespace Talmud.CisternPortions
open Catalog

def feasible (v : Person) (a b c d : Nat) :=
  v=«sumkhos» ∧ 12≤a ∧ 6≤b ∧ 4≤c ∧ 3≤d

theorem least (n : Nat) :
    (∃ a b c d, feasible «sumkhos» a b c d ∧ a+b+c+d=n) ↔ 25≤n := by
  constructor
  · rintro ⟨a,b,c,d,h,k⟩; unfold feasible at h; omega
  · intro h; exact ⟨12,6,4,n-22,by simp [feasible]; omega⟩

theorem unique (a b c d : Nat) (h : feasible «sumkhos» a b c d) (k : a+b+c+d≤25) :
    a=12 ∧ b=6 ∧ c=4 ∧ d=3 := by
  unfold feasible at h; omega

theorem twoSets (a b c d e f g h : Nat) (one : feasible «sumkhos» a b c d)
    (two : feasible «sumkhos» e f g h) :
    48 < a+b+c+d+e+f+g+h := by
  unfold feasible at *
  omega

end Talmud.CisternPortions
