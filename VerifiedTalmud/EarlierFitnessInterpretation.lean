import VerifiedTalmud.Catalog

namespace Talmud.EarlierFitnessInterpretation
open Catalog

/- SOURCE: Shabbat 136a:8.
MODELING: Compare the analogy advanced by Rabbi Yose son of Rabbi Yehuda and Rabbi Elazar son of Rabbi Shimon with the sages' prior-fitness distinction. Restrict to the contrastive example. -/

def analogy (p : Person) (commonStatus : Prop) (purified : Prop) := p=«rabbi-yose-b-yehudah» ∧ (commonStatus → purified)

def distinction (commonStatus : Prop) (earlierFit : Prop) (purified : Prop) := commonStatus ∧ ¬earlierFit → ¬purified

theorem disputedExtension (commonStatus : Prop) (earlierFit : Prop) (purified : Prop) : commonStatus → ¬earlierFit → (analogy «rabbi-yose-b-yehudah» commonStatus purified ↔ ¬distinction commonStatus earlierFit purified) := by
  unfold analogy distinction at *
  grind

theorem priorFitnessRequired (commonStatus : Prop) (earlierFit : Prop) (purified : Prop) : analogy «rabbi-yose-b-yehudah» commonStatus purified → distinction commonStatus earlierFit purified → commonStatus → earlierFit ∧ purified := by
  unfold analogy distinction at *
  grind

end Talmud.EarlierFitnessInterpretation
