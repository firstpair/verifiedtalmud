import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:2:3. Hiyya bar Ada’s question about a fixed quarter measure meets the example of a larger personal gulp.
MODEL: Compare the amount threshold only, independently of other conditions. Do not identify the schools with their founders.
-/
namespace Talmud.PersonalGulp
open Catalog

def reaches (fixed personal drank : Nat) :=
  fixed≤drank ∧ drank<personal

theorem reverses (q p : Nat) :
    (∃ d, reaches q p d) ↔ q<p := by
  constructor
  · rintro ⟨d,a,b⟩; omega
  · intro h; exact ⟨q,Nat.le_refl q,h⟩

theorem notUniform (q p r : Nat) (large : q<p) (small : r<q) :
    (∃ d, reaches q p d) ∧ (∃ d, reaches r q d) := by
  rw [reverses,reverses]
  exact ⟨large,small⟩

def dateVolume (v : Person) (flesh pit air : Nat) :=
  if v=«rabbi-yose-b-zevida» then flesh+pit else flesh+pit+air

theorem compressed (a b e n : Nat) :
    (dateVolume «rabbi-yose-b-zevida» a b e ≤ n ∧ n<a+b+e) ↔
      a+b≤n ∧ n-(a+b)<e := by
  simp [dateVolume]; omega

end Talmud.PersonalGulp
