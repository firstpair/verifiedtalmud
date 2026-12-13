import VerifiedTalmud.Catalog

namespace Talmud.DelayedRemoval
open Catalog
set_option autoImplicit false

/- Take the increase against the initial amount. Use exact whole units. -/
def restricted (reader : Person) (delayed : Prop) (initial increase : Nat) :=
  reader = «rabbi-yose-b-chanina» ∧ delayed ∧ initial ≤ 200*increase

theorem first_hit (n k : Nat) :
    restricted «rabbi-yose-b-chanina» True n k ↔ (n+199)/200 ≤ k := by
  simp [restricted]
  omega

theorem timing_matters (n k : Nat) (h : 0 < n) :
    restricted «rabbi-yose-b-chanina» True (200*n) n ∧
    ¬restricted «rabbi-yose-b-chanina» True (200*n) (n-1) ∧
    ¬restricted «rabbi-yose-b-chanina» False (200*n) k := by
  simp [restricted]
  omega

def estimate (p : Person) (original picked remaining : Nat) :=
  p = «rav-bivi» ∧ picked ≤ original ∧ original ≤ remaining ∧ original-picked = remaining-original

theorem sample (a b c : Nat) (h : estimate «rav-bivi» a b c) :
    b+c = 2*a ∧ (a ≤ 200*(c-a) ↔ a ≤ 100*(c-b)) := by
  unfold estimate at h
  omega

end Talmud.DelayedRemoval
