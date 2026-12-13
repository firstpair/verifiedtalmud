import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 16b:2-5. Rabbi’s two messages to Ḥiyya reflect opposing readings of the thirtieth day.
MODEL: Count completed whole days and whether a further day has started. Model the release condition separately from which message arrived.
-/
namespace Talmud.AdmonitionPartialDay
open Catalog

def test (v : Person) (recipient : Person) (credit started : Prop) (completed : Nat) := v=«rabi» ∧ recipient=«rabbi-chiyya» ∧ (30≤completed ∨ credit ∧ started ∧ 30≤completed+1)

theorem criterion (s : Prop) (c : Nat) :
    test «rabi» «rabbi-chiyya» True s c ∧ ¬test «rabi» «rabbi-chiyya» False s c ↔ s ∧ c=29 := by
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> grind

theorem boundary (c : Nat) :
    test «rabi» «rabbi-chiyya» True True c ↔ test «rabi» «rabbi-chiyya» False False (c+1) := by
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> grind

end Talmud.AdmonitionPartialDay
