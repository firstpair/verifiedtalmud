import VerifiedTalmud.Catalog

namespace Talmud.InheritedSale
open Catalog

/- SOURCE: Bava Batra 156a:3–8.
MODELING: Only the inherited-property sale age is tested. Use completed years with the final year below twenty still excluded. Assume other qualifications. -/

def eligible (report : Option Person) (years : Nat) :=
  (if report=some «shmuel-(amora)» then 20 else 18) ≤ years

theorem difference (n : Nat) : (eligible none n ∧ ¬eligible (some «shmuel-(amora)») n) ↔ n=18 ∨ n=19 := by
  simp [eligible]; omega

theorem delay (d : Nat) : (∀ n, eligible none n → eligible (some «shmuel-(amora)») (n+d)) ↔ 2≤d := by
  simp [eligible]
  constructor
  · intro h; specialize h 18; omega
  · intro h n k; omega

end Talmud.InheritedSale
