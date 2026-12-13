import VerifiedTalmud.Catalog

namespace Talmud.ExileClocks
open Catalog
set_option autoImplicit false

/-! SOURCE 12a:15. MODELING synchronized ordinal year labels,
without choosing an absolute date or resolving the Jubilee discussion. -/
def clocks (year : Person → Nat → Nat) :=
  ∀ event, year «nebuchadnezzar» event = year «jehoiakim» event + 1

theorem distance (y : Person → Nat → Nat) (h : clocks y) (a b : Nat) :
    y «nebuchadnezzar» b - y «nebuchadnezzar» a =
    y «jehoiakim» b - y «jehoiakim» a := by
  rw [h a,h b]
  omega

theorem labels (y : Person → Nat → Nat) (h : clocks y) (a b : Nat) :
    (y «jehoiakim» a = 7 ∧ y «jehoiakim» b = 18) ↔
    (y «nebuchadnezzar» a = 8 ∧ y «nebuchadnezzar» b = 19) := by
  rw [h a,h b]
  omega

theorem distinct (y : Person → Nat → Nat) (h : clocks y) (a b : Nat)
    (x : y «jehoiakim» a = 7) (z : y «nebuchadnezzar» b = 19) :
    a ≠ b ∧ y «jehoiakim» b - y «jehoiakim» a = 11 := by
  rw [h b] at z
  exact ⟨fun e => by subst b; omega,by omega⟩

end Talmud.ExileClocks
