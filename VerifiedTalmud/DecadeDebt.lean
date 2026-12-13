import VerifiedTalmud.Catalog

namespace Talmud.DecadeDebt
open Catalog
set_option autoImplicit false

/-! Offset to the next remission in a regular seven-year cycle.
The ten-year example does not identify the legal mechanism. -/
def occurs (years first atYear : Nat) :=
  atYear ≤ years ∧ ∃ k, atYear = first + 7*k

theorem ten_years (d : Nat) (h : d ≤ 7) : ∃ t, occurs 10 d t :=
  ⟨d,by omega,0,by omega⟩

theorem twice (d : Nat) (l : 1 ≤ d) (h : d ≤ 7) :
    (∃ a b, a < b ∧ occurs 10 d a ∧ occurs 10 d b) ↔ d ≤ 3 := by
  constructor
  · rintro ⟨a,b,ab,⟨_,k,rfl⟩,hb,j,rfl⟩
    omega
  · intro k
    exact ⟨d,d+7,by omega,⟨by omega,0,by omega⟩,by omega,1,by omega⟩

inductive Assignment where | pledgeFirst | documentFirst
def pledgeVoice : Assignment → Person
  | .pledgeFirst => «rav-nachman-b-yaakov»
  | .documentFirst => «rav-sheshet»
def documentVoice : Assignment → Person
  | .pledgeFirst => «rav-sheshet»
  | .documentFirst => «rav-nachman-b-yaakov»

def explains (a : Assignment) (p : Person) (secured written : Prop) :=
  (p = pledgeVoice a ∧ secured) ∨ (p = documentVoice a ∧ written)

theorem robust (s w : Prop) :
    (∀ a, explains a «rav-sheshet» s w) ↔ s ∧ w := by
  have h : «rav-sheshet» ≠ «rav-nachman-b-yaakov» := by decide
  constructor
  · intro k
    have x := k .pledgeFirst
    have y := k .documentFirst
    simp [explains,pledgeVoice,documentVoice,h] at x y
    exact ⟨y,x⟩
  · rintro ⟨s,w⟩ a
    cases a <;> simp [explains,pledgeVoice,documentVoice,s,w]

theorem anonymous_solution (a : Assignment) (s w : Prop) :
    (explains a «rav-nachman-b-yaakov» s w ∨ explains a «rav-sheshet» s w) ↔ s ∨ w := by
  cases a <;> simp [explains,pledgeVoice,documentVoice] <;> grind

theorem no_attribution :
    ¬ ∃ p, ∀ a, explains a p True False := by
  rintro ⟨p,h⟩
  have x := h .pledgeFirst
  have y := h .documentFirst
  simp [explains,pledgeVoice] at x y
  exact (by decide : «rav-nachman-b-yaakov» ≠ «rav-sheshet») (x.symm.trans y)

end Talmud.DecadeDebt
