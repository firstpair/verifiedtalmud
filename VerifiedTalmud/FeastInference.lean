import VerifiedTalmud.Catalog

namespace Talmud.FeastInference
open Catalog

/- SOURCE: Chullin 4b:8–10.
MODELING: Isolate the proof from Jehoshaphat's meal invoked by Shmuel. Suppose human persuasion here came by speech alone or involved food. Use the exclusion of words alone only as the proposed reply. -/

def evidence (p : Person) (persuasion : Prop) (wordsOnly : Prop) (food : Prop) := p=«shmuel-(amora)» ∧ persuasion ∧ (persuasion → wordsOnly ∨ food)

def reply (wordsOnly : Prop) := ¬wordsOnly

theorem missingBridge (persuasion : Prop) (wordsOnly : Prop) (food : Prop) : evidence «shmuel-(amora)» persuasion wordsOnly food → ¬food → wordsOnly ∧ ¬reply wordsOnly := by
  unfold evidence reply at *
  grind

theorem limitOfPersuasionAlone (wordsOnly : Prop) : evidence «shmuel-(amora)» True wordsOnly True ∧ evidence «shmuel-(amora)» True wordsOnly False ↔ wordsOnly := by
  unfold evidence at *
  grind

end Talmud.FeastInference
