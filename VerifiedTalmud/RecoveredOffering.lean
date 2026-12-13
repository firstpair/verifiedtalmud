import VerifiedTalmud.Catalog
/-! Temurah 15a:4–8. SOURCE: loss at designation, recovery and
atonement. MODEL: restrict to a replacement already designated.
Keep the temporal resolution apart from the second resolution,
which varies the authority followed by Rabbi Yehuda. -/
namespace Talmud.RecoveredOffering
open Catalog

def severe (speaker : Person) (found atone : Nat) :=
  speaker = «shimon-bar-yochai» ∨ (speaker = «rabbi-yehudah-b-ilai» ∧ atone ≤ found)

def follows (reporter : Person) (rabbi : Bool) (found atone : Nat) :=
  reporter = «rabbi-yehudah-b-ilai» ∧ (rabbi=true ∨ atone ≤ found)

theorem gap (f a : Nat) :
    (severe «shimon-bar-yochai» f a ∧ ¬ severe «rabbi-yehudah-b-ilai» f a) ↔ f<a := by
  simp +decide [severe]

theorem boundary (a : Nat) :
    severe «rabbi-yehudah-b-ilai» a a ∧ ¬ severe «rabbi-yehudah-b-ilai» a (a+1) := by
  simp +decide [severe]

theorem shift (f a k : Nat) : severe «rabbi-yehudah-b-ilai» (f+k) (a+k) ↔ severe «rabbi-yehudah-b-ilai» f a := by
  simp [severe]

theorem late (f a : Nat) (h : a≤f) (b : Bool) :
    follows «rabbi-yehudah-b-ilai» b f a ∧ severe «rabbi-yehudah-b-ilai» f a ∧ severe «shimon-bar-yochai» f a := by
  simp [severe,follows,h]

theorem distinguish (f a : Nat) :
    (¬ (follows «rabbi-yehudah-b-ilai» true f a ↔ follows «rabbi-yehudah-b-ilai» false f a)) ↔ f<a := by
  simp [follows]

theorem reports (f a : Nat) (b : Bool) :
    (follows «rabbi-yehudah-b-ilai» b f a ↔ severe «rabbi-yehudah-b-ilai» f a) ↔ (b=false ∨ a≤f) := by
  cases b <;> simp +decide [follows,severe]

theorem noSwap (f a : Nat) :
    ¬ (severe «rabbi-yehudah-b-ilai» f a ∧ ¬ severe «shimon-bar-yochai» f a) := by
  simp [severe]

end Talmud.RecoveredOffering
