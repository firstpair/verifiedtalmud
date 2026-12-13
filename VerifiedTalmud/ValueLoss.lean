import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 5:5:1,3. The disputed comparison concerns one compensation
component in a case already assumed liable, not a general law of damages.
MODEL: a negative change in valuation yields no positive award under the
difference calculation. The rival estimate is an independent input.
-/

namespace Talmud.ValueLoss
open Catalog

def award (view : Option Person) (prior later direct n : Nat) :=
  (view = none ∧ n = prior - later) ∨
  (view = some «rabban-shimon-b-gamliel-(ii)» ∧ n = direct)

theorem agrees (a b direct : Nat) :
    (∃ n, award none a b direct n ∧
      award (some «rabban-shimon-b-gamliel-(ii)») a b direct n) ↔
      (direct = 0 ∧ a ≤ b) ∨ a = b + direct := by
  simp [award]
  omega

theorem increasing (a b d x y : Nat) (gain : a ≤ b) (positive : 0 < d)
    (h : award none a b d x)
    (k : award (some «rabban-shimon-b-gamliel-(ii)») a b d y) :
    x = 0 ∧ y - x = d ∧ x < y := by
  simp [award] at *
  omega

theorem noConversion (a b : Nat) :
    ¬∃ f : Nat → Nat, ∀ d x y, award none a b d x →
      award (some «rabban-shimon-b-gamliel-(ii)») a b d y → f x = y := by
  rintro ⟨f,h⟩
  simp [award] at h
  have first := h 1
  have second := h 2
  grind

def objection (speaker : Person) (paternity eligible : Prop) :=
  speaker = «rebbi-uqba» ∧ paternity ∧ ¬eligible

theorem narrowed (father husband : Prop)
    (h : objection «rebbi-uqba» father husband) :
    ¬∃ test : Prop → Prop, (test father ↔ father ∧ husband) ∧
      (test father ↔ father ∧ True) := by
  rintro ⟨_, first, second⟩
  exact h.2.2 (first.mp (second.mpr ⟨h.2.1,trivial⟩)).2

end Talmud.ValueLoss
