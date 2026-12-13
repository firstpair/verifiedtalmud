import VerifiedTalmud.Catalog

namespace Talmud.ErrorAxisCounts
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 7:1:10.
MODELING: Rav Hisda's reported question concerns error about Sabbath. Compare the two candidate counts in the expanded discussion, one per lapse or one per affected Sabbath. Assume positive counts and at least one work on each day, all within one category. Do not resolve the question. -/

def question (p : Person) (works : Nat) (days : Nat) (liability : Nat) := p=«rav-chisda» ∧ 0<days ∧ days≤works ∧ (liability=1 ∨ liability=days)

theorem countingAllActs (works : Nat) (days : Nat) (liability : Nat) : question «rav-chisda» works days liability → (liability=works ↔ liability=days ∧ days=works) := by
  unfold question at *
  grind

theorem distinctCountingSchemes (works : Nat) (days : Nat) (liability : Nat) : question «rav-chisda» works days liability → 1<days → days<works → liability<works ∧ (liability>1 ↔ liability=days) := by
  unfold question at *
  grind

end Talmud.ErrorAxisCounts
