import VerifiedTalmud.Catalog

namespace Talmud.RoyalApprovals
open Catalog

/- SOURCE: Pesachim 56a:2–3.
MODELING: Use the reported split of six acts of Hezekiah into three approved and three unapproved. Consider arbitrary selections without replacement. No ordering or independent evaluation of the acts is assumed. -/

def selection (king : Person) (a b : Nat) :=
  king=«hezekiah» ∧ a≤3 ∧ b≤3

theorem mixed (a b : Nat) (h : selection «hezekiah» a b) (n : 4≤a+b) :
    0<a ∧ 0<b := by
  simp [selection] at h
  omega

theorem complement (a b : Nat) (h : selection «hezekiah» a b) :
    a>b ↔ 3-a < 3-b := by
  simp [selection] at h
  omega

theorem sharp (k : Nat) :
    (∀ a b, selection «hezekiah» a b → k≤a+b → 0<a ∧ 0<b) ↔ 4≤k := by
  constructor
  · intro h
    have x := h 3 0 (by simp [selection])
    omega
  · intro h a b e n
    exact mixed a b e (by omega)

end Talmud.RoyalApprovals
