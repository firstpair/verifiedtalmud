import VerifiedTalmud.Catalog
import VerifiedTalmud.Sukkah
/-! 22b:6–7. Encode Rav Pappa’s comparison qualitatively. Assume the sunny area on a nonempty floor is strictly greater than the corresponding opening measured on a common scale. No fixed magnification is inferred. -/
namespace Talmud.RoofEquality
open Catalog

open Sukkah
def expands (teacher : Person) (opening : Nat) (f : Floor) := teacher = «rav-pappa» ∧ opening < f.sun

theorem necessary (o : Nat) (f : Floor) (e : expands «rav-pappa» o f) (v : f.sun ≤ shade f) :
    2*o < f.area := by
  rw [floor_bound] at v
  have k := e.2
  omega

theorem equalAbove (o : Nat) (f : Floor) (e : expands «rav-pappa» o f) (h : 2*o = f.area) :
    ¬ f.sun ≤ shade f := by
  intro v
  have k := necessary o f e v
  omega

theorem room (n o : Nat) :
    (∃ f : Floor, f.area = n ∧ expands «rav-pappa» o f ∧ f.sun ≤ shade f) ↔ 2*o + 2 ≤ n := by
  constructor
  · rintro ⟨f,he,h,v⟩
    rw [floor_bound] at v
    have k := h.2
    omega
  · intro h
    let f : Floor := ⟨n,o+1,by omega,by omega⟩
    refine ⟨f,rfl,⟨rfl,Nat.lt_succ_self _⟩,(floor_bound f).mpr ?_⟩
    change o+1 ≤ n/2
    omega

end Talmud.RoofEquality
