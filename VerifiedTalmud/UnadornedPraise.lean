import VerifiedTalmud.Catalog

namespace Talmud.UnadornedPraise
open Catalog

/- SOURCE: Ketubot 17a:2.
MODELING: The same refrain at Zeira’s ordination. Consider the song’s imagery, without treating it as biography. -/

def refrain (p : Person) (cosmetics : Prop) (rouge : Prop) (braiding : Prop) (grace : Prop) := p=«rav-zera» ∧ ¬cosmetics ∧ ¬rouge ∧ ¬braiding ∧ grace

theorem noPrerequisite (cosmetics : Prop) (rouge : Prop) (braiding : Prop) (grace : Prop) : refrain «rav-zera» cosmetics rouge braiding grace → ¬(grace → cosmetics ∨ rouge ∨ braiding) := by
  unfold refrain at *
  grind

theorem notAGeneralRule (cosmetics : Prop) (rouge : Prop) (braiding : Prop) (grace : Prop) : refrain «rav-zera» cosmetics rouge braiding grace → ¬refrain «rav-zera» cosmetics rouge braiding False ∧ ¬(cosmetics ∨ rouge ∨ braiding) := by
  unfold refrain at *
  grind

end Talmud.UnadornedPraise
