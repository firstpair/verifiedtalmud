import VerifiedTalmud.Catalog
/-! 31a:3. Days are numbered within Av. Model only the seasonal restriction. -/
namespace Talmud.AvWoodCutoff
open Catalog

def past (p : Person) (day : Nat) := (p = «rabbah-b-nachmani» ∨ p = «rav-yosef-b-chiyya» ∨ p = «rabbi-eliezer-b-hyrcanus») ∧ day ≥ 15
theorem boundary (d : Nat) : (¬ past «rabbah-b-nachmani» d ∧ past «rav-yosef-b-chiyya» (d+1)) ↔ d = 14 := by
  simp [past]; omega
theorem stable (d k : Nat) (h : past «rabbi-eliezer-b-hyrcanus» d) : past «rabbah-b-nachmani» (d+k) ∧ past «rav-yosef-b-chiyya» (d+k) := by
  simp [past] at *; omega

end Talmud.AvWoodCutoff
