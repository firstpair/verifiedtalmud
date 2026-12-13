import VerifiedTalmud.Catalog
/-! 113a:4. CORRECTION The closing objection changes the compliance case alone. Model three successive stages for each ground. -/
namespace Talmud.WritRelease
open Catalog

inductive Ground where | absence | refusal deriving DecidableEq
inductive Stage where | silent | promise | deed deriving DecidableEq
abbrev release (who : Option Person) (g : Ground) (s : Stage) :=
  s = .deed ∨ (who = none ∧ g = .refusal ∧ s = .promise)

theorem retained (g : Ground) (s : Stage) : release (some «rava») g s → release none g s := by
  simp [release]; grind

theorem exactCorrection (g : Ground) (s : Stage) :
    (release none g s ∧ ¬ release (some «rava») g s) ↔ g = .refusal ∧ s = .promise := by
  cases g <;> cases s <;> decide

end Talmud.WritRelease
