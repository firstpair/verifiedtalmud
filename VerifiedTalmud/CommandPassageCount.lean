import VerifiedTalmud.Catalog

namespace Talmud.CommandPassageCount
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:2:7.
MODELING: The unqualified name Rabbi Yonatan marks the reported eighteen commands. Apply Rabbi Hiyya bar Adda's starting point and test including earlier commands from the same account. No wider identity assumed. -/

def reading (p : Person) (inside : Nat) (earlier : Nat) (total : Nat) := p=«rabbi-yonatan» ∧ inside=18 ∧ total=earlier+inside

theorem sameCorrespondence (inside : Nat) (earlier : Nat) (total : Nat) : reading «rabbi-yonatan» inside earlier total → (total=18 ↔ earlier=0) := by
  unfold reading at *
  grind

theorem excessDiagnostic (inside : Nat) (earlier : Nat) (total : Nat) : reading «rabbi-yonatan» inside earlier total → total-18=earlier ∧ (18<total ↔ 0<earlier) := by
  unfold reading at *
  grind

end Talmud.CommandPassageCount
