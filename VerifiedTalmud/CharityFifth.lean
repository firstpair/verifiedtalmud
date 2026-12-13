import VerifiedTalmud.Catalog

namespace Talmud.CharityFifth
open Catalog
set_option autoImplicit false

/-! Ketubot 50a:2–4. SOURCE: Usha's ceiling, the double tenth,
and the two accounts of the friend who intervened. MODELING: the
wealth and gifts use a common subdivision, with exact tenths when
those equations are assumed. No rule about rounding is proposed. -/

def within (wealth gift : Nat) := 5 * gift ≤ wealth

inductive Calculation where | remainder | equal
  deriving DecidableEq

def proposedBy : Calculation → Option Person
  | .remainder => none
  | .equal => some «rav-ashi»

def twoTenths (c : Calculation) (w first second : Nat) :=
  10 * first = w ∧
    (if c = .equal then 10 * second = w else 10 * second + first = w)

theorem exact_ceiling (c : Calculation) (h : proposedBy c = some «rav-ashi»)
    (w a b : Nat) (k : twoTenths c w a b) (gift : Nat) :
    within w gift ↔ gift ≤ a + b := by
  cases c <;> simp [proposedBy,twoTenths,within] at *
  omega

theorem residual_gap (w a b : Nat) (h : twoTenths .remainder w a b) :
    100 * (a + b) = 19 * w ∧ 100 * (a - b) = w := by
  simp [twoTenths] at h
  omega

theorem identify_base (c : Calculation) (w a b : Nat) (positive : 0 < w)
    (h : twoTenths c w a b) :
    (5 * (a + b) = w) ↔ proposedBy c = some «rav-ashi» := by
  cases c <;> simp [proposedBy,twoTenths] at *
  all_goals omega

theorem split_budget (w a b : Nat) :
    within w (a + b) ↔ within w a ∧ 5 * b ≤ w - 5 * a := by
  unfold within
  omega

theorem repeated_ceiling (w a b : Nat) (first : 5 * a = w) (positive : 0 < b)
    (second : within (w - a) b) :
    ¬ within w (a + b) ∧ 25 * (a + b) ≤ 9 * w := by
  unfold within at *
  omega

inductive Story where | friend | donor
def roles : Story → Option Person × Person
  | .friend => (none,«rabbi-yeshevav»)
  | .donor => (some «rabbi-yeshevav»,«rabbi-akiva»)

theorem roles_linked (s : Story) :
    (roles s).1 = some «rabbi-yeshevav» ↔ (roles s).2 = «rabbi-akiva» := by
  cases s <;> decide

theorem event_alone (w gift : Nat) (excess : ¬ within w gift) :
    ¬ ∃ infer : Nat → Nat → Person, ∀ s, ¬ within w gift →
      infer w gift = (roles s).2 := by
  rintro ⟨f,h⟩
  exact (by decide : «rabbi-yeshevav» ≠ «rabbi-akiva»)
    ((h .friend excess).symm.trans (h .donor excess))

end Talmud.CharityFifth
