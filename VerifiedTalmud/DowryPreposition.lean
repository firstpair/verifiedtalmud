import VerifiedTalmud.Catalog

namespace Talmud.DowryPreposition
open Catalog
set_option autoImplicit false

def estimate (p : Person) (l : Prop) (w r : Nat) := p=«rav-ashi» ∧ ((l → w=800 ∧ r=400) ∧ (¬l → w=400 ∧ r=200))

theorem ratio (l : Prop) (w r : Nat) (x : estimate «rav-ashi» l w r) : w=2*r ∧ (w>400 ↔ l) := by
  unfold estimate at *
  by_cases z : l <;> simp_all <;> omega

theorem revision (l : Prop) (w r : Nat) (x : estimate «rav-ashi» l w r) : (r-200=200 ↔ l) ∧ (r=200 ↔ ¬l) := by
  unfold estimate at *
  by_cases z : l <;> simp_all <;> omega

end Talmud.DowryPreposition
