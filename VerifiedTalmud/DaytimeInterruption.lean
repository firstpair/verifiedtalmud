import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 26b:13. Two versions of Rava's answer in 26b:10 and 13, with the immediate examination in 26b:14.
MODEL: Compare only the bar of temporary unfitness.
-/
namespace Talmud.DaytimeInterruption
open Catalog

def usable (v : Person) (strict : Bool) (start gap finish : Prop) :=
  v = «rava» ∧ start ∧ finish ∧ (strict = true → ¬ gap)

theorem diagnostic (a b c : Prop) :
    (usable «rava» false a b c ∧ ¬ usable «rava» true a b c) ↔ a ∧ b ∧ c := by
  simp [usable]
  grind

theorem evidence (a c : Prop) :
    (usable «rava» true a False c ↔ usable «rava» false a False c) ∧
    (usable «rava» true a False c → ¬ usable «rava» true a True c ∧
      usable «rava» false a True c) := by
  simp [usable]

end Talmud.DaytimeInterruption
