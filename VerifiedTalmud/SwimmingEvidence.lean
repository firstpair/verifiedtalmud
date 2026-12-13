import VerifiedTalmud.Catalog
/-! 51b:13. Rav Yehuda reports Shmuel’s distance test. Include the qualifications for motion with the current. -/
namespace Talmud.SwimmingEvidence
open Catalog

def evidence (a b : Person) (size dist : Nat) (drifting ahead : Bool) :=
  a = «rav-yehudah-b-yechezkel» ∧ b = «shmuel-(amora)» ∧ size ≤ dist ∧ (drifting = false ∨ ahead = true)


theorem current (s d : Nat) (h : s ≤ d) (a : Bool) :
    evidence «rav-yehudah-b-yechezkel» «shmuel-(amora)» s d true a ↔ a = true := by simp [evidence,h]

theorem monotone (s d e : Nat) (flow lead : Bool) (h : evidence «rav-yehudah-b-yechezkel» «shmuel-(amora)» s d flow lead) (le : d ≤ e) :
    evidence «rav-yehudah-b-yechezkel» «shmuel-(amora)» s e flow lead := by exact ⟨h.1,h.2.1,Nat.le_trans h.2.2.1 le,h.2.2.2⟩

end Talmud.SwimmingEvidence
