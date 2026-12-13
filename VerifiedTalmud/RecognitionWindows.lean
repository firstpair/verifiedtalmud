import VerifiedTalmud.Catalog
/-! 74a:4. WINDOWS In Rav Naḥman’s report, separate the immediate moment, the rest of seven days and the later period. -/
namespace Talmud.RecognitionWindows
open Catalog

inductive Witness where | midwife | mother | father deriving DecidableEq
inductive Time where | birth | week | later deriving DecidableEq
def trusted (p : Person) (w : Witness) (t : Time) :=
  p = «rav-nachman-b-yaakov» ∧ (w = .father ∨ t = .birth ∨ (w = .mother ∧ t = .week))

theorem period (t : Time) :
    (trusted «rav-nachman-b-yaakov» .mother t ∧ ¬trusted «rav-nachman-b-yaakov» .midwife t) ↔ t = .week := by
  cases t <;> simp [trusted]

theorem permanent (w : Witness) : (∀ t, trusted «rav-nachman-b-yaakov» w t) ↔ w = .father := by
  constructor
  · intro h; simpa [trusted] using h .later
  · intro e; simp [e,trusted]

end Talmud.RecognitionWindows
