import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 68a:13-14. Rava invokes Rabbi Yoḥanan against Shmuel on relinquishment between courtyards.
MODEL: Require an otherwise effective renunciation. The distinction tested is between one courtyard and two.
-/
namespace Talmud.AcrossYards
open Catalog

def test (v : Person) (valid across : Prop) := valid ∧ (¬across ∨ v=«rabbi-yochanan-b-napacha» ∨ v=«rava»)

theorem gap (v a : Prop) :
    (test «rava» v a ∧ ¬test «shmuel-(amora)» v a) ↔ v ∧ a := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»,«rava»] at * <;> grind

theorem mixed (v a : Prop) :
    (test «shmuel-(amora)» v a ∨ test «shmuel-(amora)» v (¬a)) ↔ test «rabbi-yochanan-b-napacha» v a := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»,«rava»] at * <;> grind

end Talmud.AcrossYards
