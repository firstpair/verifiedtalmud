import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 32b:5-6. Abaye cites seventy sevens in response to uncertainty over timing. The Gemara still asks about the day.
MODEL: Use the English 490-year interpretation as a relative year label. Days are zero-based inside an arbitrary positive-length year. This is an information argument, not historical dating.
-/
namespace Talmud.ProphecyPrecision
open Catalog

def possible (v : Person) (length year day : Nat) :=
  v=«abaye» ∧ year=70*7 ∧ day<length

theorem ambiguity (n : Nat) :
    (∃ a b, possible «abaye» n 490 a ∧ possible «abaye» n 490 b ∧ a≠b) ↔ 2≤n := by
  constructor
  · rintro ⟨a,b,h,k,v⟩; unfold possible at *; omega
  · intro h; exact ⟨0,1,by simp [possible]; omega⟩

theorem beforeAfter (n d : Nat) :
    (∃ a b, possible «abaye» n 490 a ∧ possible «abaye» n 490 b ∧ a<d ∧ d≤b) ↔ 0<d ∧ d<n := by
  constructor
  · rintro ⟨a,b,h,k,x,y⟩; unfold possible at *; omega
  · intro h; exact ⟨0,d,by simp [possible]; omega⟩

end Talmud.ProphecyPrecision
