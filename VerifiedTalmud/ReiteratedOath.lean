import VerifiedTalmud.Catalog

namespace Talmud.ReiteratedOath
open Catalog
set_option autoImplicit false

def oaths (p : Person) (z : Prop) (n : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ ((z → n=1) ∧ (¬z → n=3))

theorem inference (z : Prop) (n : Nat) (x : oaths «rebbi-yose-b-rebbu-abun» z n) : (z ↔ n<2) ∧ (¬z ↔ 2<n) := by
  unfold oaths at *
  grind

theorem contrast (z : Prop) (n m : Nat) (x : oaths «rebbi-yose-b-rebbu-abun» z n) (y : oaths «rebbi-yose-b-rebbu-abun» (¬z) m) : n+m=4 ∧ (n<m ↔ z) := by
  unfold oaths at *
  by_cases k : z <;> grind

end Talmud.ReiteratedOath
