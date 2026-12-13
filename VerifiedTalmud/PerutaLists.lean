import VerifiedTalmud.Catalog

namespace Talmud.PerutaLists
open Catalog
set_option autoImplicit false

/-! DISPUTE 55a:12–19. Integral subunits, with scale set by
one peruta. The issue is opening a case, not continuing one. -/
def openCase (judge : Person) (unit claim : Nat) :=
  0 < claim ∧ (judge = «rav-ketina» ∨ (judge = «levi-b-sisi» ∧ unit ≤ claim))

theorem exact_gap (u c : Nat) :
    (openCase «rav-ketina» u c ∧ ¬openCase «levi-b-sisi» u c) ↔ 0 < c ∧ c < u := by
  simp [openCase,show «levi-b-sisi» ≠ «rav-ketina» by decide]
  omega

theorem detectable (u : Nat) :
    (∃ c, openCase «rav-ketina» u c ∧ ¬openCase «levi-b-sisi» u c) ↔ 1 < u := by
  simp only [exact_gap]
  constructor
  · rintro ⟨c,h⟩
    omega
  · intro h
    exact ⟨1,by omega⟩

theorem combine (u a b : Nat)
    (ha : openCase «rav-ketina» u a ∧ ¬openCase «levi-b-sisi» u a)
    (hb : openCase «rav-ketina» u b ∧ ¬openCase «levi-b-sisi» u b) :
    openCase «levi-b-sisi» u (a+b) ↔ u-a ≤ b := by
  rw [exact_gap] at ha hb
  simp [openCase,show «levi-b-sisi» ≠ «rav-ketina» by decide]
  omega

end Talmud.PerutaLists
