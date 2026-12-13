import VerifiedTalmud.Catalog

namespace Talmud.ProportionalTransfer
open Catalog

/- SOURCE: Shabbat 142a:14–15.
MODELING: Compare Rabbi Eliezer's definite-terumah assessment with proportional assessment. Use equal parts in the original mixture, one sacred, and compare a one-unit threshold by clearing denominators. -/

def full (p : Person) (sample : Nat) := p=Person.eliezer ∧ 1≤sample

def scaled (sample : Nat) (parts : Nat) := parts≤sample

theorem subunitTransfer (sample : Nat) (parts : Nat) : 2≤parts → (¬(full Person.eliezer sample ↔ scaled sample parts) ↔ 0<sample ∧ sample<parts) := by
  unfold full scaled at *
  grind

theorem firstCommonThreshold (sample : Nat) (parts : Nat) : 2≤parts → (full Person.eliezer sample ∧ scaled sample parts ∧ ¬scaled (sample-1) parts ↔ sample=parts) := by
  unfold full scaled at *
  grind

end Talmud.ProportionalTransfer
