import VerifiedTalmud.Catalog

namespace Talmud.EvidenceForDowry
open Catalog

/- SOURCE: Ketubot 68a:12–14.
MODELING: Distinguish Shmuel's broad use of estimated intent from the narrower inference one could have drawn from Yehuda's example of a prior marriage. Assume adequate evidence from either source. -/

def exampleOnly (earlierGift : Prop) := earlierGift

def estimate (p : Person) (earlierGift : Prop) (otherEvidence : Prop) := p=«shmuel-(amora)» ∧ (earlierGift ∨ otherEvidence)

theorem scopeGained (earlierGift : Prop) (otherEvidence : Prop) : estimate «shmuel-(amora)» earlierGift otherEvidence ∧ ¬exampleOnly earlierGift ↔ otherEvidence ∧ ¬earlierGift := by
  unfold exampleOnly estimate at *
  grind

theorem effectOfRemovingAPrecedent (earlierGift : Prop) (otherEvidence : Prop) : estimate «shmuel-(amora)» earlierGift otherEvidence → (estimate «shmuel-(amora)» False otherEvidence ↔ otherEvidence) := by
  unfold estimate at *
  grind

end Talmud.EvidenceForDowry
