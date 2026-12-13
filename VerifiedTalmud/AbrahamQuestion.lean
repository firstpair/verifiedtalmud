import VerifiedTalmud.Catalog

namespace Talmud.AbrahamQuestion
open Catalog

/- SOURCE: Taanit 27b:3–5.
MODELING: Abraham raises the case without a standing Temple. Model the two routes to credit described in the dialogue, with reading effective in the absence case. This is a sufficient-grounds model, without exclusivity claims beyond the narrative. -/

def ground (asker : Person) (temple service reading : Prop) :=
  asker = «abraham» ∧ ((temple ∧ service) ∨ (¬temple ∧ reading))

theorem both (s r : Prop) : (∀ t, ground «abraham» t s r) ↔ s ∧ r := by
  constructor
  · intro h
    have a := h True
    have b := h False
    unfold ground at *
    grind
  · unfold ground
    grind

theorem addedCase (t s r : Prop) :
    (ground «abraham» t s r ∧ ¬(t ∧ s)) ↔ ¬t ∧ r := by
  unfold ground
  grind

end Talmud.AbrahamQuestion
