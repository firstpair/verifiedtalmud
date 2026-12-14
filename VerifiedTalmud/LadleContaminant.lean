import VerifiedTalmud.Catalog

namespace Talmud.LadleContaminant
open Catalog

/- SOURCE: Niddah 27b:8.
MODELING: Treat the Rabbis’ material premise as an assumed lower bound. Dust and extraneous dirt partition the sample additively. This does not ascribe a quantitative reason to Shimon. -/

def sample (ladle : Nat) (extra : Nat) (dirt : Nat) (dust : Nat) := ladle+extra=dirt+dust

def premise (ladle : Nat) (dust : Nat) := ladle≤dust

theorem hiddenUpperBound (ladle : Nat) (extra : Nat) (dirt : Nat) (dust : Nat) : sample ladle extra dirt dust → (premise ladle dust ↔ dirt≤extra) := by
  unfold sample premise at *
  grind

theorem adequacyOfSizeAlone (ladle : Nat) (extra : Nat) : 0<ladle → ∃ d t : Nat, sample ladle extra d t ∧ ¬premise ladle t := by
  exact fun h => ⟨extra+1,ladle-1,by unfold sample premise; constructor <;> omega⟩

end Talmud.LadleContaminant
