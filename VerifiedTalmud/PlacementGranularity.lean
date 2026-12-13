import VerifiedTalmud.Catalog
/-! 7a:4. Volumes are measured in arbitrary equal units, with an olive-bulk of size z. -/
namespace Talmud.PlacementGranularity
open Catalog

def liable (report view : Person) (oil : Bool) (z n : Nat) :=
  report = «rav-yosef-b-chiyya» ∧ (if oil ∧ view = «rabbi-meir» then 0 < n else z ≤ n)
theorem range (oil : Bool) (z n : Nat) :
    (liable «rav-yosef-b-chiyya» «rabbi-meir» oil z n ∧ ¬ liable «rav-yosef-b-chiyya» «rabbi-yehudah-b-ilai» oil z n) ↔
    oil = true ∧ 0 < n ∧ n < z := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  cases oil <;> simp [liable,h]
theorem least (z : Nat) : (∃ n, liable «rav-yosef-b-chiyya» «rabbi-meir» true z n ∧ ¬ liable «rav-yosef-b-chiyya» «rabbi-yehudah-b-ilai» true z n) ↔ 2 ≤ z := by
  constructor
  · rintro ⟨n,h⟩
    have d := (range true z n).mp h
    omega
  · intro h
    exact ⟨1,(range true z 1).mpr ⟨rfl, by decide, by omega⟩⟩

end Talmud.PlacementGranularity
