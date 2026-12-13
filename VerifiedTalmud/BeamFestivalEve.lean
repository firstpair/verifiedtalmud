import VerifiedTalmud.Catalog
/-! 31b:1. Model Shmuel’s reconstruction as reported by Rav Yehuda. Count days, with the festival beginning at the indexed boundary. -/
namespace Talmud.BeamFestivalEve
open Catalog

def available (speaker source : Person) (building : Bool) (broken festival : Nat) :=
  speaker = «rav-yehudah-b-yechezkel» ∧ source = «shmuel-(amora)» ∧ building = false ∧ broken < festival
theorem delay (b : Bool) (n f : Nat) :
    (available «rav-yehudah-b-yechezkel» «shmuel-(amora)» b n f ∧ ¬ available «rav-yehudah-b-yechezkel» «shmuel-(amora)» b (n+1) f) ↔
    b = false ∧ f = n+1 := by
  cases b <;> simp [available] <;> omega
theorem earlier (n m f : Nat) (h : m ≤ n) (k : available «rav-yehudah-b-yechezkel» «shmuel-(amora)» false n f) :
    available «rav-yehudah-b-yechezkel» «shmuel-(amora)» false m f ∧ ¬ available «rav-yehudah-b-yechezkel» «shmuel-(amora)» true m f := by
  simp [available] at *; omega

end Talmud.BeamFestivalEve
