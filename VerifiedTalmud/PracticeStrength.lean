import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 62b:8. Shmuel, Huna and Yoḥanan characterize the same rule as law, custom or observed practice.
MODEL: Use the English interpretation as an ordered scale from noninterference through private response to public instruction. This does not identify which Eliezer ben Yaakov is intended.
-/
namespace Talmud.PracticeStrength
open Catalog

def supports (v : Person) (level : Nat) :=
  level ≤ if v=«shmuel-(amora)» then 2 else if v=«rav-huna» then 1 else 0

theorem privateLevel (n : Nat) :
    supports «rav-huna» n ∧ ¬supports «rabbi-yochanan-b-napacha» n ↔ n=1 := by
  simp [supports,«shmuel-(amora)»,«rav-huna»,«rabbi-yochanan-b-napacha»]; omega

theorem publicLevel (n : Nat) :
    supports «shmuel-(amora)» n ∧ ¬supports «rav-huna» n ↔ n=2 := by
  simp [supports,«shmuel-(amora)»,«rav-huna»]; omega

end Talmud.PracticeStrength
