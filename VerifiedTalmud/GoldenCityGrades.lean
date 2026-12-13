import VerifiedTalmud.Catalog

namespace Talmud.GoldenCityGrades
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:1:10.
MODELING: Encode Meir’s liability and Eliezer’s permission with the common coherence condition that a permitted act carries no liability. Sages prohibit without imposing liability. -/

def meir (p : Person) (liable : Prop) := p=«rabbi-meir» ∧ liable

def eliez (p : Person) (permitted : Prop) := p=Person.eliezer ∧ permitted

def sages (permitted : Prop) (liable : Prop) := ¬permitted ∧ ¬liable

theorem middleVerdict (permitted : Prop) (liable : Prop) : ¬meir «rabbi-meir» liable ∧ ¬eliez Person.eliezer permitted ↔ sages permitted liable := by
  unfold meir eliez sages at *
  grind

theorem insufficientDistinction (permitted : Prop) (liable : Prop) : sages permitted liable → eliez Person.eliezer True ∧ ¬sages True liable ∧ meir «rabbi-meir» True ∧ ¬sages permitted True := by
  unfold meir eliez sages at *
  grind

end Talmud.GoldenCityGrades
