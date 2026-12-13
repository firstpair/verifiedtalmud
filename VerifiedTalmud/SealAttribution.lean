import VerifiedTalmud.Catalog

namespace Talmud.SealAttribution
open Catalog

/- SOURCE: Chullin 49b:14.
MODELING: Formalize only the attribution problem in Rava’s recollection of Rav Nahman. The flags are the verdicts for himtza and bar himtza in that order. Huna bar Hinana and Huna son of Rav Nahman supply the ordering. -/

def recalled (via source : Person) (a b : Prop) :=
  via=rava ∧ source=«rav-nachman-b-yaakov» ∧ ((a ∧ ¬b) ∨ (b ∧ ¬a))
def resolved (speaker : Person) (a b : Prop) :=
  speaker=«rav-huna-b-chinana» ∧ ¬a ∧ b

theorem symmetric (x y : Prop) :
    recalled rava «rav-nachman-b-yaakov» x y ↔ recalled rava «rav-nachman-b-yaakov» y x := by
  unfold recalled
  grind

theorem sufficient (x y : Prop) (h : recalled rava «rav-nachman-b-yaakov» x y) :
    (resolved «rav-huna-b-chinana» x y ↔ y) ∧ (resolved «rav-huna-b-chinana» x y ↔ ¬x) := by
  unfold recalled at h
  unfold resolved
  grind

theorem notDetermined :
    ¬∀ x y, recalled rava «rav-nachman-b-yaakov» x y → resolved «rav-huna-b-chinana» x y := by
  intro h
  have z := h True False
  simp [recalled,resolved] at z

end Talmud.SealAttribution
