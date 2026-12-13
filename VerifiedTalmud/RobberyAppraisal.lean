import VerifiedTalmud.Catalog

namespace Talmud.RobberyAppraisal
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 9:1:1.
MODELING: At taking, the sheep is valued as bare value plus fleece then present. Later growth enters only the comparison. Hold other prices fixed. -/

def award (base : Nat) (fleece : Nat) (due : Nat) := due=base+fleece

theorem growthExcluded (base : Nat) (fleece : Nat) (growth : Nat) (due : Nat) : award base fleece due → base+fleece+growth-due=growth := by
  unfold award at *
  grind

theorem equalLaterAssets (base : Nat) (fleece : Nat) (growth : Nat) (due : Nat) : award base fleece due → award base (fleece+growth) (due+growth) ∧ (due=base+fleece+growth ↔ growth=0) := by
  unfold award at *
  grind

end Talmud.RobberyAppraisal
