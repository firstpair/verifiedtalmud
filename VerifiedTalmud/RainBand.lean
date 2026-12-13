import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 3:9:1. Honi rejects both a drizzle and a raging downpour.
MODEL: Treat the ordered descriptions as an abstract discrete intensity scale, with intermediate intensity accepted. No physical measurements supplied.
-/
namespace Talmud.RainBand
open Catalog

def fits (speaker : Person) (low high x : Nat) :=
  speaker = «choni-hameagel1» ∧ low < x ∧ x < high

theorem possible (l h : Nat) :
    (∃ x, fits «choni-hameagel1» l h x) ↔ l+2 ≤ h := by
  simp [fits]
  constructor
  · rintro ⟨x,p,q⟩; omega
  · intro p; exact ⟨l+1,by omega,by omega⟩

theorem notMore (l h x : Nat) (p : fits «choni-hameagel1» l h x) :
    ∃ y, x < y ∧ ¬ fits «choni-hameagel1» l h y := by
  exact ⟨h,p.2.2,by simp [fits]⟩

end Talmud.RainBand
