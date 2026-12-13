import VerifiedTalmud.Catalog

namespace Talmud.PurimContinuity
open Catalog

/- SOURCE: Megillah 7a:19.
MODELING: Project the clauses cited by Rav Yosef and Rav Nahman bar Yitzhak onto two successive generations. Keep observance and memory distinct. A possible bridge assumes observance carries memory. -/

def days (p : Person) (daysA : Prop) (daysB : Prop) := p=«rav-yosef-b-chiyya» ∧ daysA ∧ daysB

def memory (p : Person) (memoryA : Prop) (memoryB : Prop) := p=«rav-nahman-b-yitzhak» ∧ memoryA ∧ memoryB

def bridge (daysA : Prop) (daysB : Prop) (memoryA : Prop) (memoryB : Prop) := (daysA → memoryA) ∧ (daysB → memoryB)

theorem linkingTheClauses (daysA : Prop) (daysB : Prop) (memoryA : Prop) (memoryB : Prop) : days «rav-yosef-b-chiyya» daysA daysB → (memory «rav-nahman-b-yitzhak» memoryA memoryB ↔ bridge daysA daysB memoryA memoryB) := by
  unfold days memory bridge at *
  grind

theorem asymmetry (daysA : Prop) (daysB : Prop) (memoryA : Prop) (memoryB : Prop) : memory «rav-nahman-b-yitzhak» memoryA memoryB → bridge daysA daysB memoryA memoryB ∧ (¬days «rav-yosef-b-chiyya» daysA daysB ↔ ¬daysA ∨ ¬daysB) := by
  unfold days memory bridge at *
  grind

end Talmud.PurimContinuity
