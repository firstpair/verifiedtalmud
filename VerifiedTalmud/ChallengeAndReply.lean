import VerifiedTalmud.Catalog

namespace Talmud.ChallengeAndReply
open Catalog

/- SOURCE: Sotah 42b:2.
MODELING: Distinguish Yohanan's interpretation of the address from the answering wordplay on David as ben ish. Treat both as explanatory steps rather than historical claims. -/

def challenge (p : Person) (divine : Prop) (bold : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (divine → bold)

def reply (p : Person) (bold : Prop) (son : Prop) := p=«king-david» ∧ (bold → son)

theorem interpretiveChain (divine : Prop) (bold : Prop) (son : Prop) : challenge «rabbi-yochanan-b-napacha» divine bold → reply «king-david» bold son → divine → son := by
  unfold challenge reply at *
  grind

theorem needForTheSecondLink (divine : Prop) (bold : Prop) (son : Prop) : divine → ¬son → (challenge «rabbi-yochanan-b-napacha» divine bold ↔ ¬reply «king-david» bold son) := by
  unfold challenge reply at *
  grind

end Talmud.ChallengeAndReply
