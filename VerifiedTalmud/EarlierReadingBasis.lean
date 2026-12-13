import VerifiedTalmud.Catalog

namespace Talmud.EarlierReadingBasis
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:1:12.
MODELING: Model Justus's challenge as a chronology objection to dependence on an already available institution. Distinguish the later editor's account. No absolute dating. -/

def timing (p : Person) (edict : Nat) (institution : Nat) := p=«ezra» ∧ edict<institution

def available (institution : Nat) (editor : Nat) := institution≤editor

theorem originalDependenceImpossible (edict : Nat) (institution : Nat) : timing «ezra» edict institution → ¬available institution edict := by
  unfold timing available at *
  grind

theorem laterComparison (edict : Nat) (institution : Nat) (editor : Nat) : timing «ezra» edict institution → available institution editor → edict<editor ∧ available institution institution := by
  unfold timing available at *
  grind

end Talmud.EarlierReadingBasis
