import VerifiedTalmud.Catalog

namespace Talmud.FoldIntent
open Catalog

/- SOURCE: Shabbat 147a:8.
MODELING: Use Pappa’s contrast to analyze Zeira’s two prohibitions. The additional premise that each fold has a listed purpose is needed to infer gathering. -/

def rule (p : Person) (gather : Prop) (adorn : Prop) (allowed : Prop) := p=«rav-pappa» ∧ (gather → ¬allowed) ∧ (adorn → allowed)

theorem purposeInference (gather : Prop) (adorn : Prop) (allowed : Prop) : rule «rav-pappa» gather adorn allowed → gather ∨ adorn → ¬allowed → gather ∧ ¬adorn := by
  unfold rule at *
  grind

theorem witnessToUnderdetermination (allowed : Prop) : ¬allowed → rule «rav-pappa» True False allowed ∧ rule «rav-pappa» False False allowed := by
  unfold rule at *
  grind

end Talmud.FoldIntent
