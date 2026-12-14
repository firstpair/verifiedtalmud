import VerifiedTalmud.Catalog

namespace Talmud.NullificationResidue
open Catalog

/- SOURCE: Nedarim 82a:1–2.
MODELING: Huna attributes the cited ruling to Yosei. Model the Gemara’s argument assuming two exhaustive categories and that affliction would leave no residual ban. The Rabbis’ classification stays open. -/

def account (reporter teacher : Person) (a b c : Prop) := reporter=«rav-huna» ∧ teacher=«rabbi-yose-b-chalafta» ∧ (a ∨ b) ∧ (b → ¬c)

theorem elimination (personal : Prop) (affliction : Prop) (residue : Prop) : account «rav-huna» «rabbi-yose-b-chalafta» personal affliction residue → residue → personal ∧ ¬affliction := by
  unfold account at *
  grind

theorem limitOfReversal  : account «rav-huna» «rabbi-yose-b-chalafta» True False False ∧ account «rav-huna» «rabbi-yose-b-chalafta» False True False := by
  unfold account at *
  grind

end Talmud.NullificationResidue
