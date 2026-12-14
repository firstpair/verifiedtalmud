import VerifiedTalmud.Catalog

namespace Talmud.HaircutExemplar
open Catalog

/- SOURCE: Sanhedrin 22b:22.
MODELING: Use an arbitrary numerical feature faithfully reproduced in Ben Elasa's example. Separate costs and motives from accurate observation. -/

def exemplar (speaker subject : Person) (a b : Nat) := speaker=rabi ∧ subject=«ben-elasa» ∧ a=b

theorem transmission (model : Nat) (priest : Nat) (observed : Nat) : exemplar rabi «ben-elasa» model priest → ∀ d : Nat, model≤observed+d → observed≤model+d → priest≤observed+d ∧ observed≤priest+d := by
  unfold exemplar at *
  grind

theorem inconsistentReports (model : Nat) (priest : Nat) (observed : Nat) : exemplar rabi «ben-elasa» model priest → observed≠model → ¬exemplar rabi «ben-elasa» observed priest := by
  unfold exemplar at *
  grind

end Talmud.HaircutExemplar
