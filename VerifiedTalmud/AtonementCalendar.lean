import VerifiedTalmud.Catalog

namespace Talmud.AtonementCalendar
open Catalog

/- SOURCE: Shevuot 2b:2–3.
MODELING: Compare Meir's common atonement scope with Shimon’s assignment to festivals and Yom Kippur, restricted to the two cases lacking initial awareness, excluding the separate New Moon issue. -/

def atonementCalendar (p : Person) (initial : Prop) (final : Prop) (yomKippur : Prop) :=
 (p=«rabbi-meir» ∧ (¬initial)) ∨ (p=«shimon-bar-yochai» ∧ (¬initial ∧ (final ↔ yomKippur)))

theorem contrast (initial : Prop) (final : Prop) (yomKippur : Prop) : atonementCalendar «rabbi-meir» initial final yomKippur ∧ ¬atonementCalendar «shimon-bar-yochai» initial final yomKippur ↔ ¬initial ∧ ¬(final ↔ yomKippur) := by
  have ne : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold atonementCalendar; grind

theorem intersection (initial : Prop) (final : Prop) (yomKippur : Prop) : atonementCalendar «rabbi-meir» initial final yomKippur ∧ atonementCalendar «shimon-bar-yochai» initial final yomKippur ↔ ¬initial ∧ (final ↔ yomKippur) := by
  have ne : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold atonementCalendar; grind

end Talmud.AtonementCalendar
