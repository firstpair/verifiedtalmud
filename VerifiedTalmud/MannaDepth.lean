import VerifiedTalmud.Catalog

namespace Talmud.MannaDepth
open Catalog
set_option autoImplicit false

/-! Yoma 76a:5–10. Formalize the numerical reasoning in the
derashah. These assumptions describe a textual analogy, not a
physical model of precipitation. -/
theorem uneven_terrain (low high clearance : Nat) (h : low < high) :
    ¬ ∃ surface, surface = low + clearance ∧ surface = high + clearance := by
  omega

theorem valley_depth (low high surface : Nat) (terrain : low ≤ high)
    (cover : surface = high + 15) :
    surface - low = (high - low) + 15 ∧ (surface - low = 15 ↔ low = high) := by
  omega

/-- Model the objector's refusal to infer proportionality
from opening sizes alone by leaving the two unit depths free.
Do not ascribe any alternative depth to Rabbi Tarfon. -/
inductive Reading where | analogy | question

def speaker : Reading → Person
  | .analogy => «rabbi-elazar-hamodai»
  | .question => «rabbi-tarfon»

def constraints (v : Reading) (flood manna : Nat) :=
  v = .analogy → flood = manna

/-- Express depths in half cubits so the common contribution of
each of the two windows is integral. -/
def scenario (v : Reading) (height : Nat) :=
  ∃ f m : Nat, 2*f = 30 ∧ 8*m = 2*height ∧ constraints v f m

theorem forced_height (v : Reading) (h : speaker v = «rabbi-elazar-hamodai») (z : Nat) :
    scenario v z ↔ z = 60 := by
  cases v <;> simp [speaker,«rabbi-elazar-hamodai»,«rabbi-tarfon»] at h
  constructor
  · rintro ⟨f,m,x,y,k⟩
    have := k rfl
    omega
  · rintro rfl
    exact ⟨15,15,rfl,rfl,fun _ => rfl⟩

theorem objection (v : Reading) (h : speaker v = «rabbi-tarfon») :
    scenario v 60 ∧ scenario v 64 := by
  cases v <;> simp [speaker,«rabbi-elazar-hamodai»,«rabbi-tarfon»] at h
  exact ⟨⟨15,15,rfl,rfl,by simp [constraints]⟩,⟨15,16,rfl,rfl,by simp [constraints]⟩⟩

theorem infer_analogy (v : Reading) :
    (∀ z, scenario v z → z = 60) ↔ speaker v = «rabbi-elazar-hamodai» := by
  constructor
  · intro k
    cases v
    · rfl
    · have := k 64 (objection .question rfl).2
      omega
  · exact fun h z => (forced_height v h z).mp

theorem equal_numbers (openings flood manna : Nat) (nonzero : 0 < openings)
    (proportion : openings * manna = openings * (4 * flood)) :
    manna = 4 * flood := by
  exact Nat.eq_of_mul_eq_mul_left nonzero proportion

end Talmud.MannaDepth
