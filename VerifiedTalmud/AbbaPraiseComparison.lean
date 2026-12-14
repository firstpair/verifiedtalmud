import VerifiedTalmud.Catalog

namespace Talmud.AbbaPraiseComparison
open Catalog

/- SOURCE: Sanhedrin 39b:12.
MODELING: Treat the two mentions of fear as equally weighted before the modifier, with a positive increment for the explicit intensifier. Compare the wording only. -/

def abrahamText (p : Person) (common : Nat) (first : Nat) := p=«abraham» ∧ first=common

def obadiahText (p : Person) (common : Nat) (bonus : Nat) (second : Nat) := p=«obadiah» ∧ second=common+bonus

theorem sourceOfTheDifference (common : Nat) (bonus : Nat) (first : Nat) (second : Nat) : abrahamText «abraham» common first → obadiahText «obadiah» common bonus second → (first<second ↔ 0<bonus) := by
  unfold abrahamText obadiahText at *
  grind

theorem stableComparison (common : Nat) (bonus : Nat) (first : Nat) (second : Nat) : abrahamText «abraham» common first → obadiahText «obadiah» common bonus second → ∀ c a b : Nat, abrahamText «abraham» c a → obadiahText «obadiah» c bonus b → b-a=second-first := by
  unfold abrahamText obadiahText at *
  grind

end Talmud.AbbaPraiseComparison
