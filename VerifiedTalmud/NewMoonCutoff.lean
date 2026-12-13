import VerifiedTalmud.Catalog
/-! Jerusalem Rosh Hashanah 4:4:1–3. Represent arrival by ordered
units from dawn. Restrict to arrivals before the end of the day. Treat
minḥa as the start of the late interval. No exact clock hour is assumed. -/
namespace Talmud.NewMoonCutoff
open Catalog

def restored (p : Person) (t day : Nat) := p = «rabban-yochanan-b-zakkai» ∧ t < day
def prior (t cutoff day : Nat) := t < cutoff ∧ t < day
theorem gained (t m d : Nat) : restored «rabban-yochanan-b-zakkai» t d ∧ ¬prior t m d ↔ m ≤ t ∧ t < d := by
  simp [restored,prior]
  omega
theorem nonempty (m d : Nat) : (∃ t, restored «rabban-yochanan-b-zakkai» t d ∧ ¬prior t m d) ↔ m < d := by
  simp only [gained]
  constructor
  · rintro ⟨t,a,b⟩
    omega
  · exact fun h => ⟨m,Nat.le_refl _,h⟩
def majority (reporter : Person) (t day : Nat) := reporter = «rebbi-ada-from-caesarea» ∧ day < 2*t
theorem later (t m d : Nat) (h : restored «rabban-yochanan-b-zakkai» t d ∧ ¬prior t m d)
    (late : majority «rebbi-ada-from-caesarea» m d) : majority «rebbi-ada-from-caesarea» t d := by
  rw [gained] at h
  unfold majority at *
  exact ⟨rfl,by omega⟩
theorem boundary (m d : Nat) (h : m < d) :
    (∀ t, restored «rabban-yochanan-b-zakkai» t d ∧ ¬prior t m d → majority «rebbi-ada-from-caesarea» t d) ↔ d < 2*m := by
  constructor
  · intro all
    exact (all m ((gained m m d).mpr ⟨Nat.le_refl _,h⟩)).2
  · exact fun h t a => later t m d a ⟨rfl,h⟩

end Talmud.NewMoonCutoff
