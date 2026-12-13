import VerifiedTalmud.Catalog

namespace Talmud.CountingClauses
open Catalog
set_option autoImplicit false

def counts (p : Person) (n k : Nat) := p=«rabbi-elazar-b-pedat» ∧ k=n ∨ p=«rav-nahman-b-yitzhak» ∧ k=n+n

theorem extra (n a b : Nat) (x : counts «rabbi-elazar-b-pedat» n a) (y : counts «rav-nahman-b-yitzhak» n b) : b-a=n ∧ (a=b ↔ n=0) := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «rav-nahman-b-yitzhak» := by decide
  unfold counts at *
  grind

theorem inverse (n a b : Nat) (x : counts «rabbi-elazar-b-pedat» a n) (y : counts «rav-nahman-b-yitzhak» b n) : a=b+b ∧ (a>b ↔ n>0) := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «rav-nahman-b-yitzhak» := by decide
  unfold counts at *
  grind

end Talmud.CountingClauses
