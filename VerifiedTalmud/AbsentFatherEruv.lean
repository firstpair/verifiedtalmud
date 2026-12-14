import VerifiedTalmud.Catalog

namespace Talmud.AbsentFatherEruv
open Catalog
set_option autoImplicit false

def limitCase (p : Person) (n b : Nat) (f a : Prop) := p=«rabbi-yannai» ∧ ((b=4 ∨ b=5) ∧ (a ↔ (f ∧ n≤b) ∨ (¬f ∧ n<6)))

theorem bound (n b : Nat) (f a : Prop) (h : limitCase «rabbi-yannai» n b f a) : (a → n≤5) ∧ (n≤4 → a) := by
  unfold limitCase at *
  grind

theorem switch (n b : Nat) (a c : Prop) (h : limitCase «rabbi-yannai» n b True a) (k : limitCase «rabbi-yannai» n b False c) : (a≠c ↔ n=5 ∧ b=4) := by
  unfold limitCase at *
  grind

end Talmud.AbsentFatherEruv
