import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 67b:7. Read the dispute at 67b:5 with the two possible premises about a pot used that day.
MODEL: A pot is prohibited in the example. Its imparted taste is either detrimental or beneficial. Compare the consequences of each premise.
-/
namespace Talmud.PotTaste
open Catalog

def prohibits (v : Person) (detracts : Prop) :=
  v = «rabbi-meir» ∨ v = «shimon-bar-yochai» ∧ ¬ detracts

def sameDay (v : Person) (detracts : Prop) :=
  v = «rav-huna-b-chiya» ∧ ¬ detracts

theorem compatible (d : Prop) (h : sameDay «rav-huna-b-chiya» d) :
    prohibits «rabbi-meir» d ∧ prohibits «shimon-bar-yochai» d := by
  unfold sameDay at h
  unfold prohibits
  grind

theorem distinguishes (d : Prop) :
    (prohibits «rabbi-meir» d ∧ ¬ prohibits «shimon-bar-yochai» d) ↔
    ¬ sameDay «rav-huna-b-chiya» d := by
  simp [prohibits, sameDay, «rabbi-meir», «shimon-bar-yochai»]

end Talmud.PotTaste
