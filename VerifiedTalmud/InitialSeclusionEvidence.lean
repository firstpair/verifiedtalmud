import VerifiedTalmud.Catalog

namespace Talmud.InitialSeclusionEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 6:3:1–2.
MODELING: Following Joshua’s attribution, test the two witnesses for seclusion and one for subsequent impurity. Warning is assumed. -/

def initialSeclusionEvidence (p : Person) (early : Nat) (late : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (2≤early ∧ 1≤late)

theorem criterion (early : Nat) (late : Nat) (h : early+late=3) : initialSeclusionEvidence «rabbi-yehoshua-b-hananyah» early late ↔ early=2 ∧ late=1 := by
  unfold initialSeclusionEvidence at *
  grind

theorem consequence (early : Nat) (late : Nat) (h : initialSeclusionEvidence «rabbi-yehoshua-b-hananyah» early late) : initialSeclusionEvidence «rabbi-yehoshua-b-hananyah» (early-1) (late+1) ↔ 3≤early := by
  unfold initialSeclusionEvidence at *
  grind

end Talmud.InitialSeclusionEvidence
