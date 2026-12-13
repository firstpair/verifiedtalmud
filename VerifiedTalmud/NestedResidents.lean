import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 75b:8-10. Bivi corrects the report of three residents. Shmuel singles out two inside and one outside.
MODEL: Restrict to three residents across two occupied courtyards. Do not assign a numbered Adda bar Ahava or retain the corrected attribution to Rebbi.
-/
namespace Talmud.NestedResidents
open Catalog

def restricted (v : Person) (inner outer : Nat) :=
  inner+outer=3 ∧ 0<inner ∧ 0<outer ∧ (v=«shmuel-(amora)» → inner≥2)

theorem test (i o : Nat) :
    restricted «rav-bivi» i o ∧ ¬restricted «shmuel-(amora)» i o ↔ i=1 ∧ o=2 := by
  simp [restricted,«rav-bivi»,«shmuel-(amora)»]; omega

theorem swap (i o : Nat) (h : restricted «rav-bivi» i o) :
    restricted «shmuel-(amora)» i o ↔ ¬restricted «shmuel-(amora)» o i := by
  simp [restricted,«rav-bivi»,«shmuel-(amora)»] at *; omega

end Talmud.NestedResidents
