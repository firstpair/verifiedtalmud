import VerifiedTalmud.Catalog

namespace Talmud.EatingLanguage
open Catalog

/- SOURCE: Zevachim 31a:12–13.
MODELING: Distinguish Yannai's dog case from the broad lexical principle tested by Ammi. The mixed halves do not combine under the quoted rule. -/

def dogCase (p : Person) (dogs : Prop) := p=«rabbi-yannai» ∧ dogs

def extension (p : Person) (dogs : Prop) (fire : Prop) := p=«rabbi-ammi» ∧ (dogs → fire)

theorem universalExtensionAtRisk (dogs : Prop) (fire : Prop) : extension «rabbi-ammi» dogs fire → ¬fire → ¬dogCase «rabbi-yannai» dogs := by
  unfold dogCase extension at *
  grind

theorem guardRequired (dogs : Prop) (fire : Prop) : dogCase «rabbi-yannai» dogs → ¬fire → ∀ g : Prop, ((dogs ∧ g → fire) ↔ ¬g) := by
  unfold dogCase at *
  grind

end Talmud.EatingLanguage
