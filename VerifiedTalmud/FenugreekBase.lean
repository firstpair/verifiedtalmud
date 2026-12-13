import VerifiedTalmud.Catalog
/-! 13a:5–6. Apply the fenugreek example proposed in support of Abaye. Isolate the base rather than a rate. -/
namespace Talmud.FenugreekBase
open Catalog

def base (p : Person) (seeds stalks : Nat) := if p = «abaye» then seeds else seeds+stalks
theorem additive (s t u v : Nat) : base «abaye» (s+t) (u+v) = base «abaye» s u + base «abaye» t v := by simp [base]
theorem indistinct (n : Nat) (h : n > 1) :
    ∃ a b c d, a+b = n ∧ c+d = n ∧ a > 0 ∧ c > 0 ∧ base «abaye» a b ≠ base «abaye» c d := by
  exact ⟨1,n-1,n,0,by omega,by omega,by omega,by omega,by simp [base]; omega⟩

end Talmud.FenugreekBase
