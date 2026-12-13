import VerifiedTalmud.Catalog
import VerifiedTalmud.ConditionalNazir
/-! 29b:3–11. Compare two tests in the Babylonian report and the different examiner in Jerusalem Nazir 4:6:5. Model vow capacity no later than physical maturity. Apply the Jerusalem fallback only as a logical comparison. -/
namespace Talmud.VowExaminations
open Catalog

def paternal (p : Person) (v m age : Nat) := age < (if p = «rabi» then m else v)
theorem interval (v m a : Nat) : paternal «rabi» v m a ∧ ¬paternal «rabbi-yose-b-yehudah» v m a ↔ v ≤ a ∧ a < m := by
  simp [paternal, show «rabbi-yose-b-yehudah» ≠ «rabi» by decide]; omega
theorem earlier (v m a : Nat) (h : v ≤ m) (x : paternal «rabbi-yose-b-yehudah» v m a) : paternal «rabi» v m a := by
  simp [paternal, show «rabbi-yose-b-yehudah» ≠ «rabi» by decide] at *; omega
theorem fallback (v m a : Nat) (h : v ≤ m) :
    ConditionalNazir.reply «rabban-shimon-b-gamliel-(ii)» (paternal «rabi» v m a) (v ≤ a) ∧
    ConditionalNazir.reply «rabban-shimon-b-gamliel-(ii)» (paternal «rabbi-yose-b-yehudah» v m a) (v ≤ a) := by
  rw [ConditionalNazir.reduce, ConditionalNazir.reduce]
  simp [paternal, show «rabbi-yose-b-yehudah» ≠ «rabi» by decide]; omega
theorem necessity (v m a : Nat) (h : v ≤ m) :
    (¬paternal «rabi» v m a → v ≤ a) ∧ (¬paternal «rabbi-yose-b-yehudah» v m a → v ≤ a) := by
  simp [paternal, show «rabbi-yose-b-yehudah» ≠ «rabi» by decide]; omega

end Talmud.VowExaminations
