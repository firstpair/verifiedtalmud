import VerifiedTalmud.Catalog

namespace Talmud.MoistSkins
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:5:1–2.
MODELING: Compare benefit from grape skins or kernels under Meir with Rav’s interpretation of the moisture distinction reported by Rav Sheshet. Fix the cistern context. Do not transfer the twelve-month olive comparison automatically. -/

def barred (p : Person) (wet : Prop) :=
  p=«rabbi-meir» ∨ (p=rav ∧ wet)

theorem difference (w : Prop) :
    (barred «rabbi-meir» w ∧ ¬barred rav w) ↔ ¬w := by
  have n : rav ≠ «rabbi-meir» := by decide
  unfold barred
  grind

theorem collection (wet : Nat → Prop) :
    (∀ i, barred «rabbi-meir» (wet i) ↔ barred rav (wet i)) ↔ ∀ i, wet i := by
  have n : rav ≠ «rabbi-meir» := by decide
  simp [barred,n]

theorem impossible :
    ¬∃ f : Prop → Prop, ∀ w, f (barred «rabbi-meir» w) ↔ barred rav w := by
  rintro ⟨f,h⟩
  have a := h True
  have b := h False
  have n : rav ≠ «rabbi-meir» := by decide
  simp [barred,n] at a b
  contradiction

end Talmud.MoistSkins
