import VerifiedTalmud.Catalog
/-! 3:4:12. The special student in the baraita. Distinguish the two genres only. -/
namespace Talmud.StudyGenres
open Catalog

def plan (speaker : Option Person) (law story : Prop) :=
  ¬ story ∧ (law → speaker = some «rebbi-abba-b-aha»)

theorem difference (l s : Prop) : plan (some «rebbi-abba-b-aha») l s ∧ ¬ plan none l s ↔ l ∧ ¬ s := by
  simp [plan]
  grind

theorem stable (s : Prop) : plan (some «rebbi-abba-b-aha») False s ↔ plan none False s := by
  simp [plan]

end Talmud.StudyGenres
