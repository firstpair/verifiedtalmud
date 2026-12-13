import VerifiedTalmud.Catalog

namespace Talmud.CouchSupport
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 2:2:1–2.
MODELING: Compare Immi’s height objection with Abba’s support objection under the discussion of Judah. Measure vertical positions in handbreadths. Passing one objection is not a complete validity test. The conclusion uses the bracketed reading only as motivation. -/

def objects (p : Person) (bed roof : Nat) (impure : Prop) :=
  (p = «rabbi-ammi» ∧ roof < bed+10) ∨ (p = «rabbi-abba» ∧ impure)

theorem precedent (b r : Nat) (i : Prop) :
    (objects «rabbi-abba» b r i ∧ ¬ objects «rabbi-ammi» b r i)
      ↔ i ∧ b+10 ≤ r := by
  have h : «rabbi-ammi» ≠ «rabbi-abba» := by decide
  unfold objects
  grind

theorem change (b r k : Nat) (i : Prop) :
    (objects «rabbi-ammi» b r i ∧ ¬ objects «rabbi-ammi» b (r+k) i)
    ↔ r < b+10 ∧ b+10-r ≤ k := by
  have h : «rabbi-ammi» ≠ «rabbi-abba» := by decide
  unfold objects
  grind

theorem noHeightRule (i : Prop) :
    ¬ ∃ g : Prop → Prop, ∀ b r, g (objects «rabbi-abba» b r i)
      ↔ objects «rabbi-ammi» b r i := by
  rintro ⟨g,k⟩
  have ne : «rabbi-ammi» ≠ «rabbi-abba» := by decide
  have a := k 0 9
  have c := k 0 10
  simp [objects,ne,Ne.symm ne] at a c
  contradiction

end Talmud.CouchSupport
