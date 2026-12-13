import VerifiedTalmud.Catalog

namespace Talmud.RiverRise
open Catalog
set_option autoImplicit false

/-! Two idealized explanations for a rise. For Rav a rain contribution
is positive, without asserting it is the whole rise. Model Shmuel's
riverbed explanation separately from his Tishrei-only report. -/
def source (p : Person) (rise rain : Nat) :=
  rain ≤ rise ∧ ((p = «rav» ∧ 0 < rain) ∨ (p = «shmuel-(amora)» ∧ rain = 0))

def exceeds (base rise rain : Nat) := base + (rise - rain) < rain

theorem danger_possible (base rise : Nat) :
    (∃ r, source «rav» rise r ∧ exceeds base rise r) ↔ base < rise := by
  simp [source,exceeds]
  constructor
  · rintro ⟨r,h⟩
    omega
  · intro h
    exact ⟨rise, by omega⟩

theorem ambiguity (base rise : Nat) (h : 0 < base) (k : base < rise) :
    ∃ a b, source «rav» rise a ∧ source «rav» rise b ∧
      exceeds base rise a ∧ ¬exceeds base rise b := by
  refine ⟨rise,1,?_,?_,?_,?_⟩ <;> simp [source,exceeds] <;> omega

theorem riverbed (base rise r : Nat) (h : source «shmuel-(amora)» rise r) :
    ¬ exceeds base rise r := by
  simp [source,show «shmuel-(amora)» ≠ «rav» by decide] at h
  simp [exceeds,h.2]

theorem cannot_infer_origin (base rise : Nat) (h : 0 < base) (k : 0 < rise) :
    source «rav» rise 1 ∧ source «shmuel-(amora)» rise 0 ∧
    ¬exceeds base rise 1 ∧ ¬exceeds base rise 0 := by
  simp [source,exceeds]
  omega

end Talmud.RiverRise
