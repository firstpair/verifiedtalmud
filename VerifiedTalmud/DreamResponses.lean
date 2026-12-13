import VerifiedTalmud.Catalog

namespace Talmud.DreamResponses
open Catalog

/- SOURCE: Berakhot 55b:14.
MODELING: Compare Samuel’s two reported uses of Scripture. Treat each citation as sufficient evidence of the response, without asserting truth of a dream. -/

def responses (p : Person) (good : Prop) (citesFalse : Prop) (citesSpeech : Prop) := p=«shmuel-(amora)» ∧ (good → citesSpeech) ∧ (¬good → citesFalse)

theorem bothMissing (good : Prop) (citesFalse : Prop) (citesSpeech : Prop) : responses «shmuel-(amora)» good citesFalse citesSpeech → citesFalse ∨ citesSpeech := by
  unfold responses at *
  grind

theorem distinctUtterance (good : Prop) (citesFalse : Prop) (citesSpeech : Prop) : responses «shmuel-(amora)» good citesFalse citesSpeech → ¬(citesFalse ↔ citesSpeech) → (good ↔ citesSpeech) := by
  unfold responses at *
  grind

end Talmud.DreamResponses
