import VerifiedTalmud.Catalog

namespace Talmud.ArkDestinations
open Catalog

/- SOURCE: Yoma 53b:15–16.
MODELING: Shimon reads the words in the ark as included in exile. Assume exclusive locations and continued association with the tablets. The rival patronymic is parenthesized. -/

def reading (p : Person) (words : Prop) := p=«shimon-bar-yochai» ∧ words

def link (babylon : Prop) (place : Prop) (words : Prop) := (words → babylon) ∧ ¬(place ∧ babylon)

theorem excludedConcealment (babylon : Prop) (place : Prop) (words : Prop) : reading «shimon-bar-yochai» words → link babylon place words → ¬place := by
  unfold reading link at *
  grind

theorem detachedContents (babylon : Prop) (place : Prop) (words : Prop) : reading «shimon-bar-yochai» words → place → ¬babylon → ¬(words → babylon) := by
  unfold reading at *
  grind

end Talmud.ArkDestinations
