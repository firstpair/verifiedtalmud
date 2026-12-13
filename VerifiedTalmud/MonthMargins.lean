import VerifiedTalmud.Catalog

/-! Jerusalem Niddah 1:3:5–7. Formalize calendar arithmetic in this
ancient discussion only. The rules are textual criteria, with no
medical or personal-status inference. A calendar month here is either
29 or 30 days. The five complete intervening months in the later case
are not the three months of the opening question. -/
namespace Talmud.MonthMargins
open Catalog

def valid (n : Nat) := n = 29 ∨ n = 30
def most (length days : Nat) := 2 * days > length ∧ days ≤ length

def responds (speaker : Person) (a b c first middle last : Nat) :=
  speaker = «rabbi-chiyya» ∧ most a first ∧ middle = b ∧ most c last

theorem strict_half (n k : Nat) (hn : valid n) :
    most n k ↔ 15 + (n - 29) ≤ k ∧ k ≤ n := by
  unfold valid at hn
  unfold most
  omega

theorem endpoint_sum (a b c x y z : Nat) (ha : valid a) (hc : valid c)
    (h : responds «rabbi-chiyya» a b c x y z) :
    b + 30 + (a - 29) + (c - 29) ≤ x + y + z := by
  obtain ⟨_,f,m,l⟩ := h
  rw [strict_half _ _ ha] at f
  rw [strict_half _ _ hc] at l
  omega

theorem limits (a b c x y z : Nat) (ha : valid a) (hb : valid b) (hc : valid c)
    (h : responds «rabbi-chiyya» a b c x y z) :
    59 ≤ x+y+z ∧ x+y+z ≤ 90 := by
  have bound := endpoint_sum _ _ _ _ _ _ ha hc h
  unfold responds most at h
  unfold valid at *
  omega

theorem ninety (a b c x y z : Nat) (ha : valid a) (hb : valid b) (hc : valid c)
    (h : responds «rabbi-chiyya» a b c x y z) :
    90 ≤ x+y+z ↔ (a = 30 ∧ b = 30 ∧ c = 30 ∧ x = a ∧ y = b ∧ z = c) := by
  unfold responds most at h
  unfold valid at *
  omega

theorem equal_totals :
    ∃ x y z u v w : Nat, x+y+z = u+v+w ∧
      responds «rabbi-chiyya» 29 30 29 x y z ∧
      ¬responds «rabbi-chiyya» 29 30 29 u v w ∧ u ≤ 29 ∧ v = 30 ∧ w ≤ 29 := by
  exact ⟨15,30,15,14,30,16,by unfold responds most; decide⟩

def reported (p : Person) (x z : Nat) :=
  p = «rav-nachman-b-yaakov» ∧ ((x = 13 ∧ z = 17) ∨ (x = 17 ∧ z = 13))

theorem orientation (x z full : Nat) (h : reported «rav-nachman-b-yaakov» x z) :
    x + full + z = full + 30 ∧ x ≠ z ∧ x + full + z = z + full + x := by
  unfold reported at h
  omega

theorem fractional (a c x z : Nat) (ha : valid a) (hc : valid c)
    (h : reported «rav-nachman-b-yaakov» x z) :
    (most a x ↔ ¬ most c z) ∧ (most a x ↔ z = 13) := by
  unfold reported at h
  unfold valid at *
  unfold most
  omega

def fourDays (authority : Person) (d : Nat) :=
  authority = «shmuel-(amora)» ∧ (d = 271 ∨ d = 272 ∨ d = 273 ∨ d = 274)

theorem consecutive (d : Nat) :
    fourDays «shmuel-(amora)» d ↔ 271 ≤ d ∧ d ≤ 274 := by
  simp [fourDays]
  omega

theorem outer_limits (x y : Nat)
    (hx : fourDays «shmuel-(amora)» x) (hy : fourDays «shmuel-(amora)» y) :
    x + 3 ≤ y ↔ x = 271 ∧ y = 274 := by
  rw [consecutive] at hx hy
  omega

end Talmud.MonthMargins
