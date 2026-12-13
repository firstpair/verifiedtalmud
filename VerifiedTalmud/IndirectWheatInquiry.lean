import VerifiedTalmud.Catalog

namespace Talmud.IndirectWheatInquiry
open Catalog

/- SOURCE: Jerusalem Talmud Demai 4:1:8.
MODELING: Represent Yonah's stated reason as allowing the possibility of omission in a crowd without distrust. Offended records the seller's challenge, not actual dishonesty. No legal permission is inferred. -/

def account (p : Person) (suspects : Prop) (forgetful : Prop) (asks : Prop) (offended : Prop) := p=«rabbi-yonah» ∧ ¬suspects ∧ forgetful ∧ asks ∧ offended

def alternative (suspects : Prop) (forgetful : Prop) (asks : Prop) := asks → suspects ∨ forgetful

theorem questionNeedNotAccuse (suspects : Prop) (forgetful : Prop) (asks : Prop) (offended : Prop) : account «rabbi-yonah» suspects forgetful asks offended → ¬(asks → suspects) ∧ alternative suspects forgetful asks := by
  unfold account alternative at *
  grind

theorem reactionNotProof (suspects : Prop) (forgetful : Prop) (asks : Prop) (offended : Prop) : account «rabbi-yonah» suspects forgetful asks offended → ¬(offended → suspects) ∧ ¬(asks ∧ offended → suspects) := by
  unfold account at *
  grind

end Talmud.IndirectWheatInquiry
