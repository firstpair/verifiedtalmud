import VerifiedTalmud.Catalog

namespace Talmud.SpyCalendar
open Catalog

/- SOURCE: Taanit 29a:3–7.
MODELING: Count the mission from the day Moses sent the scouts through the eighth of Av inclusively. Assume a thirty-day Sivan. The day following the eight completed days begins the ninth. Abaye’s full Tammuz is tested against the shorter month. -/

def elapsed (reader : Option Person) (sivanStart avDays : Nat) :=
  (31-sivanStart) + (if reader=some abaye then 30 else 29) + avDays

def departure (p : Person) (before : Nat) :=
  if p=«miriam» then before+7 else before

theorem twoCounts (d : Nat) : (elapsed (some abaye) 29 d = 40 ↔ d=8) ∧ (elapsed none 29 d = 40 ↔ d=9) := by
  simp [elapsed]; omega

theorem offset (s a : Nat) (h : s≤29) : elapsed (some abaye) (s+1) a = elapsed none s a := by
  simp [elapsed]; omega

theorem link (s : Nat) : (elapsed (some abaye) (departure «miriam» s) 8 = 40 ↔ s=22) ∧ (elapsed none (departure «miriam» s) 8 = 40 ↔ s=21) := by
  simp [elapsed,departure]; omega

end Talmud.SpyCalendar
