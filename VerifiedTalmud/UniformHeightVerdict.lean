import VerifiedTalmud.Catalog

namespace Talmud.UniformHeightVerdict
open Catalog

/- SOURCE: Eruvin 3a:27.
MODELING: With partially elevated structures, compare Rava’s common permission and the opposite common invalidation in the cited exchange. True represents fitness. -/

def both (p : Person) (sukkah : Prop) (alley : Prop) := p=rava ∧ sukkah ∧ alley

def neither (sukkah : Prop) (alley : Prop) := ¬sukkah ∧ ¬alley

theorem eliminatingSplitCases (sukkah : Prop) (alley : Prop) : ¬(both rava sukkah alley ∨ neither sukkah alley) ↔ ¬(sukkah ↔ alley) := by
  unfold both neither at *
  grind

theorem diagnosticRuling (sukkah : Prop) (alley : Prop) : (both rava sukkah alley ∨ neither sukkah alley) → ((both rava sukkah alley ↔ sukkah ∨ alley) ∧ ¬(both rava sukkah alley ∧ neither sukkah alley)) := by
  unfold both neither at *
  grind

end Talmud.UniformHeightVerdict
