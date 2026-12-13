import VerifiedTalmud.Catalog

namespace Talmud.SinaiPunctuation
open Catalog

/- SOURCE: Chagigah 6b:12–14.
MODELING: Compare Hisda's two parsings, Mar Zutra's break and Aha son of Rava's imitative vow. Treat the two animals as exclusive alternatives and do not resolve the question. -/

def reading (p : Person) (pause : Prop) (burntBull : Prop) (peaceBull : Prop) := p=«rav-chisda» ∧ peaceBull ∧ (burntBull ↔ ¬pause)

def imitation (p : Person) (burntBull : Prop) (vowBull : Prop) := p=«rav-aha-b-rava» ∧ (vowBull ↔ burntBull)

theorem fromCantillationToVow (pause : Prop) (burntBull : Prop) (peaceBull : Prop) (vowBull : Prop) : reading «rav-chisda» pause burntBull peaceBull → imitation «rav-aha-b-rava» burntBull vowBull → (pause ↔ ¬vowBull) := by
  unfold reading imitation at *
  grind

theorem uninformativeSecondClause (peaceBull : Prop) : peaceBull → reading «rav-chisda» True False peaceBull ∧ imitation «rav-aha-b-rava» False False ∧ reading «rav-chisda» False True peaceBull ∧ imitation «rav-aha-b-rava» True True := by
  unfold reading imitation at *
  grind

end Talmud.SinaiPunctuation
