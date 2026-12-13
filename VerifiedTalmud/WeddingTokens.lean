import VerifiedTalmud.Catalog

namespace Talmud.WeddingTokens
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 2:1:7.
MODELING: Read each offered proof as excluding the proposed alternative of virginity after a prior marriage. No converse evidential rule. -/

def grain (p : Person) (prior : Prop) (kernels : Prop) := p=«rabbi-yohanan-b-berokah» ∧ (kernels → ¬prior)

def news (p : Person) (prior : Prop) (jar : Prop) := p=«abba-shaul» ∧ (jar → ¬prior)

theorem jointInference (prior : Prop) (kernels : Prop) (jar : Prop) : grain «rabbi-yohanan-b-berokah» prior kernels ∧ news «abba-shaul» prior jar ↔ (kernels ∨ jar → ¬prior) := by
  unfold grain news at *
  grind

theorem missingSign (prior : Prop) (kernels : Prop) (jar : Prop) : grain «rabbi-yohanan-b-berokah» prior kernels ∧ ¬news «abba-shaul» prior jar ↔ prior ∧ jar ∧ ¬kernels := by
  unfold grain news at *
  grind

end Talmud.WeddingTokens
