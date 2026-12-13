import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Kiddushin 4:4:2. MODELING With a defect of unknown location, count the specified maternal lines checked. Distinguish the first baraita from Rav’s family-practice test. -/
namespace Talmud.MothersInquiry
open Catalog

def stop (p : Person) (examined : Nat) := p = «rabbi-meir» ∧ 4 ≤ examined
def practice (p : Person) (confirmed : Prop) := p = «rav» ∧ confirmed
theorem next (n : Nat) : ¬stop «rabbi-meir» n ∧ stop «rabbi-meir» (n+1) ↔ n = 3 := by
  simp only [stop, true_and]
  omega
theorem diverge (n : Nat) (c : Prop) :
    (stop «rabbi-meir» n ∧ ¬practice «rav» c) ↔ 4 ≤ n ∧ ¬c := by simp [stop,practice]
theorem noDepth (n : Nat) :
    practice «rav» True ∧ ¬practice «rav» False ∧ (stop «rabbi-meir» (n+4)) := by
  simp [practice,stop]

end Talmud.MothersInquiry
