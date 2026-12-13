import VerifiedTalmud.Catalog

namespace Talmud.PartialRepayment
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 10:5:1.
MODELING: A partially paid debt is secured by a document held by a third party with a deadline instruction. Test release of the original document under that clause, not ultimate entitlement to its face amount. Count the deadline itself as timely. -/

def release (p : Person) (due now : Nat) (paid : Option Nat) :=
  p = «rabbi-yose-b-chalafta» ∧ due < now ∧ ∀ t, paid = some t → due < t

theorem disputed (d n t : Nat) :
    (release «rabbi-yose-b-chalafta» d n (some t) ∧
      ¬ release «rabbi-yehudah-b-ilai» d n (some t)) ↔ d < min n t := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [release,ne]
  <;> omega

theorem absent (d n : Nat) :
    release «rabbi-yose-b-chalafta» d n none ↔ d < n := by
  simp [release]

theorem delay (d now t extra : Nat) (h : d < now) (before : t ≤ d) :
    release «rabbi-yose-b-chalafta» d now (some (t+extra)) ↔ d-t < extra := by
  simp [release]
  <;> omega

end Talmud.PartialRepayment
