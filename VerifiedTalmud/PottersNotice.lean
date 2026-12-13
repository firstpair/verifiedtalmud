import VerifiedTalmud.Catalog

namespace Talmud.PottersNotice
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 8:6:1–2.
MODELING: Use the conventional later Rabban Shimon ben Gamliel for the anonymous patronymic in the Mishnah. Parameterize the length in months of three years. No conversion of thirty days into a month. The Yose of the next discussion is not identified further. -/

def ready (p : Person) (bakerOrDyer : Prop) (years3 notice : Nat) :=
  p = «rabban-shimon-b-gamliel-(ii)» ∧
  ((bakerOrDyer ∧ years3 ≤ notice) ∨ (¬ bakerOrDyer ∧ 12 ≤ notice))

theorem gap (b : Prop) (y n : Nat) :
    (12 ≤ n ∧ ¬ ready «rabban-shimon-b-gamliel-(ii)» b y n) ↔ b ∧ 12 ≤ n ∧ n < y := by
  simp [ready]
  <;> grind

theorem residual (y n extra : Nat) :
    ready «rabban-shimon-b-gamliel-(ii)» True y (n+extra) ↔ y-n ≤ extra := by
  simp [ready]
  <;> omega

theorem clay (months : Nat) (collected : Prop) :
    ¬ (12 ≤ months ↔ collected) ↔
    (months < 12 ∧ collected) ∨ (12 ≤ months ∧ ¬ collected) := by
  grind

end Talmud.PottersNotice
