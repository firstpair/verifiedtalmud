import VerifiedTalmud.Catalog

namespace Talmud.HalfSiblingLink
open Catalog

/- SOURCE: Sanhedrin 28b:6–7.
MODELING: Restrict to actual half siblings and the indirect chain. Contrast Hisda’s acceptance of the indirect witness with Jeremiah’s rejection. Exclude independent kinship defects. -/

def hisdaBlocks (p : Person) (direct : Prop) := p=«rav-chisda» ∧ direct

def jeremiahBlocks (p : Person) (direct : Prop) (chain : Prop) := p=«rabbi-yirmeyah» ∧ (direct ∨ chain)

theorem chainAlone (direct : Prop) (chain : Prop) : jeremiahBlocks «rabbi-yirmeyah» direct chain ∧ ¬hisdaBlocks «rav-chisda» direct ↔ chain ∧ ¬direct := by
  unfold hisdaBlocks jeremiahBlocks at *
  grind

theorem sharedExclusion (direct : Prop) (chain : Prop) : direct → (hisdaBlocks «rav-chisda» direct ↔ jeremiahBlocks «rabbi-yirmeyah» direct chain) := by
  unfold hisdaBlocks jeremiahBlocks at *
  grind

end Talmud.HalfSiblingLink
