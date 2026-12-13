import VerifiedTalmud.Catalog

namespace Talmud.GrapeNames
open Catalog
set_option autoImplicit false

def outerCount (p : Person) (h z : Nat) :=
  if p = «rabbi-yehudah-b-ilai» then h else z

theorem invariant (h z : Nat) :
    outerCount «rabbi-yehudah-b-ilai» h z + outerCount «rabbi-yose-b-chalafta» h z = h+z := by
  simp [outerCount,show «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» by decide]

theorem balanced (total : Nat) :
    (∃ h z, h+z = total ∧ outerCount «rabbi-yehudah-b-ilai» h z =
      outerCount «rabbi-yose-b-chalafta» h z) ↔ total%2 = 0 := by
  simp [outerCount,show «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» by decide]
  constructor
  · rintro ⟨f,h⟩; omega
  · intro h; exact ⟨total/2,by omega⟩

end Talmud.GrapeNames
