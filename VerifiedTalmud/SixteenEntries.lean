import VerifiedTalmud.Catalog

namespace Talmud.SixteenEntries
open Catalog

/- SOURCE: Yevamot 21b:13–17.
MODELING: Count distinct entries. Rav Hillel’s reading groups eight and six with the two queried cases. Model Ashi’s additional case independently. The argument continues on the next page, so conclusions concern these counts only. -/

def fitsCount (p : Person) (queried extra : Nat) :=
  p=«rav-hillel» ∧ 8+6+queried+extra=16

theorem budget (q e : Nat) :
    fitsCount «rav-hillel» q e ↔ q≤2 ∧ e=2-q := by
  simp [fitsCount]
  omega

theorem additional (q : Nat) :
    fitsCount «rav-hillel» q 1 ↔ q=1 := by
  simp [fitsCount]
  omega

theorem hiddenChoice :
    ¬∃ f : Nat → Nat, ∀ q e, fitsCount «rav-hillel» q e → f (8+6+q+e)=q := by
  rintro ⟨f,h⟩
  have a := h 2 0 (by simp [fitsCount])
  have b := h 1 1 (by simp [fitsCount])
  change f 16 = 2 at a
  change f 16 = 1 at b
  omega

end Talmud.SixteenEntries
