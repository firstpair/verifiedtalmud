import VerifiedTalmud.Catalog
/-! 71a:13–17. Distinguish necessary conditions from an assertion of nonexistence. A report is treated as evidence of existence only under an explicit premise. -/
namespace Talmud.ParentalResemblance
open Catalog

def restricts (teacher : Person) (applies voice looks stature : Prop) :=
  teacher = «rabbi-yehudah-b-ilai» ∧ (applies → voice ∧ looks ∧ stature)

theorem oneDifference (c v a s : Prop) (h : restricts «rabbi-yehudah-b-ilai» c v a s)
    (d : ¬v ∨ ¬a ∨ ¬s) : ¬ c := by
  intro yes
  obtain ⟨hv,ha,hs⟩ := h.2 yes
  grind

theorem openPossibility : ∃ c v a s : Prop, restricts «rabbi-yehudah-b-ilai» c v a s ∧ c := by
  exact ⟨True, True, True, True, ⟨rfl,fun _ => ⟨trivial,trivial,trivial⟩⟩, trivial⟩

def never (who : Person) (occurred : Nat → Prop) := who = «shimon-bar-yochai» ∧ ∀ n, ¬occurred n
def attests (who : Person) (occurred : Nat → Prop) := who = «rabbi-yonatan» ∧ ∃ n, occurred n

theorem incompatible (f : Nat → Prop) (report : attests «rabbi-yonatan» f) : ¬ never «shimon-bar-yochai» f := by
  obtain ⟨n,h⟩ := report.2
  exact fun no => no.2 n h

def city (who : Person) (count : Nat → Nat) (f : Nat → Prop) :=
  who = «rabbi-eliezer-b-hyrcanus» ∧ ∀ n, 1 ≤ count n → ¬ f n

theorem cityReport (count : Nat → Nat) (f : Nat → Prop)
    (r : city «rabbi-eliezer-b-hyrcanus» count f) (h : attests «rabbi-yonatan» f) : ∃ n, f n ∧ count n = 0 := by
  obtain ⟨n,yes⟩ := h.2
  have k : ¬ 1 ≤ count n := fun k => r.2 n k yes
  exact ⟨n,yes,by omega⟩

end Talmud.ParentalResemblance
