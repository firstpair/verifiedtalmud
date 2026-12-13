import VerifiedTalmud.Catalog

namespace Talmud.StainOnset
open Catalog

/- SOURCE: Niddah 5a:9.
MODELING: Hanina ben Antigonus uses the onset of youth as a legal classification boundary. Treat the boundary as a given time and do not infer a biological age. -/

def included (p : Person) (onset : Nat) (now : Nat) := p=«rabbi-hanina-b-antigonos» ∧ (onset≤now)

theorem criterion (onset : Nat) (now : Nat) : included «rabbi-hanina-b-antigonos» onset now ∧ ¬included «rabbi-hanina-b-antigonos» (onset+1) now ↔ now=onset := by
  unfold included at *
  grind

theorem consequence (onset : Nat) (now : Nat) (n : Nat) : included «rabbi-hanina-b-antigonos» (onset+n) (now+n) ↔ included «rabbi-hanina-b-antigonos» onset now := by
  unfold included at *
  grind

end Talmud.StainOnset
