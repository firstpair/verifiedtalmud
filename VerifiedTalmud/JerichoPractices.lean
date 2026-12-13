import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 4:9:2. Jacob ben Sosai places agreement on cutting and heaping, with a dispute over the palms.
MODEL: Test a set of practices for joint approval only under this report.
-/
namespace Talmud.JerichoPractices
open Catalog

def approved (report judge : Person) (cut heap palms : Prop) :=
  report = «rebbi-jacob-b-sosai» ∧ ¬ heap ∧ (palms → judge = «rabbi-meir») ∧ (cut ∨ heap ∨ palms)

theorem distinguishes (c h p : Prop) :
    (approved «rebbi-jacob-b-sosai» «rabbi-meir» c h p ∧
     ¬ approved «rebbi-jacob-b-sosai» «rabbi-yehudah-b-ilai» c h p) ↔ ¬ h ∧ p := by
  simp [approved, «rabbi-meir», «rabbi-yehudah-b-ilai»]
  grind

theorem both (c h p : Prop) :
    (approved «rebbi-jacob-b-sosai» «rabbi-meir» c h p ∧
     approved «rebbi-jacob-b-sosai» «rabbi-yehudah-b-ilai» c h p) ↔ c ∧ ¬ h ∧ ¬ p := by
  simp [approved, «rabbi-meir», «rabbi-yehudah-b-ilai»]
  grind

end Talmud.JerichoPractices
