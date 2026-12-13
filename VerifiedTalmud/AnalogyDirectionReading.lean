import VerifiedTalmud.Catalog

namespace Talmud.AnalogyDirectionReading
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:1:7.
MODELING: The question following Meir concerns whether a source-side derivation reaches the target. Shared denotes accepting the paragraph’s final extension to all. -/

def transfer (p : Person) (source : Prop) (target : Prop) (shared : Prop) := p=«rabbi-meir» ∧ (shared → source → target)

theorem missingCase (source : Prop) (target : Prop) (shared : Prop) : transfer «rabbi-meir» source target shared → source → ¬target → ¬shared := by
  unfold transfer at *
  grind

theorem bridgeScope (source : Prop) (target : Prop) (shared : Prop) : shared → (transfer «rabbi-meir» source target shared ↔ (source → target)) := by
  unfold transfer at *
  grind

end Talmud.AnalogyDirectionReading
