import VerifiedTalmud.Catalog

namespace Talmud.AlreadySeated
open Catalog

/- SOURCE: Berakhot 50a:20–21.
MODELING: For a group of three compare Shmuel’s bar on splitting once seated with a narrower rule beginning at shared eating. Assume eating together follows sitting together. -/

def earlyBar (p : Person) (seated : Prop) := p=«shmuel-(amora)» ∧ seated

def lateBar (ate : Prop) := ate

theorem onsetGap (seated : Prop) (ate : Prop) : (ate → seated) → (¬(earlyBar «shmuel-(amora)» seated ↔ lateBar ate) ↔ seated ∧ ¬ate) := by
  unfold earlyBar lateBar at *
  grind

theorem insufficientExamples (seated : Prop) (ate : Prop) : ate → (ate → seated) → earlyBar «shmuel-(amora)» seated ∧ lateBar ate := by
  unfold earlyBar lateBar at *
  grind

end Talmud.AlreadySeated
