import VerifiedTalmud.Catalog

namespace Talmud.ElevatedReed
open Catalog

/- SOURCE: Eruvin 34b:4–7.
MODELING: Hisda’s mixed attribution versus the single-author alternative turns on whether a separate precaution explains the later case. Treat the latter rule as a restriction despite ordinary twilight leniency. -/

def elevatedReed (p : Person) (sameAuthor : Prop) (precaution : Prop) (restricted : Prop) := p=«rav-chisda» ∧ ((sameAuthor ∧ ¬precaution → ¬restricted))

theorem criterion (sameAuthor : Prop) (precaution : Prop) (restricted : Prop) (h : elevatedReed «rav-chisda» sameAuthor precaution restricted) (r : restricted) (n : ¬precaution) : ¬sameAuthor := by
  unfold elevatedReed at *
  grind

theorem consequence (precaution : Prop) : elevatedReed «rav-chisda» True precaution True ↔ precaution := by
  unfold elevatedReed at *
  grind

end Talmud.ElevatedReed
