import VerifiedTalmud.Catalog

namespace Talmud.AfterFastWeek
open Catalog

/- SOURCE: Taanit 29b:8.
MODELING: Compare the initial positions of Rav and Shmuel during the week containing the fast. Use days one through seven and omit the separate Thursday exception and day of the fast. -/

def ravBar (p : Person) (day : Nat) (fast : Nat) := p=rav ∧ day<fast

def shmuelBar (p : Person) (day : Nat) (fast : Nat) := p=«shmuel-(amora)» ∧ 1≤day ∧ day≤7 ∧ day≠fast

theorem postfastDisagreement (day : Nat) (fast : Nat) : 1≤day → day≤7 → day≠fast → (¬(ravBar rav day fast ↔ shmuelBar «shmuel-(amora)» day fast) ↔ fast<day) := by
  unfold ravBar shmuelBar at *
  grind

theorem whenNoLaterDayExists (fast : Nat) : 1≤fast → fast≤7 → ((∃ d : Nat, shmuelBar «shmuel-(amora)» d fast ∧ ¬ravBar rav d fast) ↔ fast<7) := by
  unfold shmuelBar ravBar
  intro h1 h2
  constructor
  · grind
  · intro h
    exact ⟨fast+1,by grind⟩

end Talmud.AfterFastWeek
