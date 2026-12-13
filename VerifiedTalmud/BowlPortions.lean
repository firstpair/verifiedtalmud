import VerifiedTalmud.Catalog

namespace Talmud.BowlPortions
open Catalog
set_option autoImplicit false

def assigned (p : Person) (counted bowl worker host : Nat) :=
  p = «rabbi-yonah» ∧ worker = counted ∧ host = bowl

theorem recover (c b w h total : Nat)
    (a : assigned «rabbi-yonah» c b w h) (s : total = c+b) :
    w+h = total ∧ (w = h ↔ c=b) := by
  unfold assigned at a
  omega

theorem cannot_infer (n : Nat) (positive : 0 < n) :
    ¬∃ f : Nat → Nat, ∀ c b w h, assigned «rabbi-yonah» c b w h →
      c+b = n → w = f n := by
  rintro ⟨f,a⟩
  have x := a n 0 n 0 ⟨rfl,rfl,rfl⟩ (by omega)
  have y := a 0 n 0 n ⟨rfl,rfl,rfl⟩ (by omega)
  omega

end Talmud.BowlPortions
