import VerifiedTalmud.Catalog

namespace Talmud.AnonymousSabbathPair
open Catalog

/- SOURCE: Shabbat 135b:2.
MODELING: Leave Huna's side unidentified. Test whether Sabbath override and eighth-day timing are linked for each view, as the response proposes. -/

def split (p : Person) (overrideA : Prop) (overrideB : Prop) := p=«rav-huna» ∧ ¬(overrideA ↔ overrideB)

def link (overrideA : Prop) (overrideB : Prop) (eighthA : Prop) (eighthB : Prop) := (overrideA ↔ eighthA) ∧ (overrideB ↔ eighthB)

theorem timingDisagreement (overrideA : Prop) (overrideB : Prop) (eighthA : Prop) (eighthB : Prop) : split «rav-huna» overrideA overrideB → link overrideA overrideB eighthA eighthB → ¬(eighthA ↔ eighthB) := by
  unfold split link at *
  grind

theorem testingTheObjection (overrideA : Prop) (overrideB : Prop) (eighthA : Prop) (eighthB : Prop) : split «rav-huna» overrideA overrideB → eighthA → eighthB → ((overrideA ↔ eighthA) ↔ ¬(overrideB ↔ eighthB)) := by
  unfold split at *
  grind

end Talmud.AnonymousSabbathPair
