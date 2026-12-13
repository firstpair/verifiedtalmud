import VerifiedTalmud.Catalog

namespace Talmud.CaveYears
open Catalog

/- SOURCE: Shabbat 33b:6–8.
MODELING: Keep the twelve years and twelve months of the cave narrative in distinct units, and permit intercalation in the first span. Interpret the two myrtle bundles under the elder’s explicit one-per-phrase explanation, not as a ritual prescription. -/

def spans (father son : Person) (first second extra : Nat) :=
  father = «shimon-bar-yochai» ∧ son = «rabbi-elazar-b-shimon» ∧
  first = 12*12+extra ∧ second = 12

theorem lowerBound (a b e : Nat) (h : spans «shimon-bar-yochai» «rabbi-elazar-b-shimon» a b e) :
    156 ≤ a+b ∧ (a+b = 156 ↔ e = 0) := by
  unfold spans at h
  omega

theorem inferLeap (a b e x y d : Nat)
    (h : spans «shimon-bar-yochai» «rabbi-elazar-b-shimon» a b e)
    (k : spans «shimon-bar-yochai» «rabbi-elazar-b-shimon» x y d) :
    a+b = x+y ↔ e=d := by
  unfold spans at *
  omega

theorem twoPhrases (n : Nat) :
    (∃ remember guard, remember < n ∧ guard < n ∧ remember ≠ guard) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨_,_,_,_,_⟩
    omega
  · intro h
    exact ⟨0,1,by omega⟩

end Talmud.CaveYears
