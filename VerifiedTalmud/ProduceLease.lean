import VerifiedTalmud.Catalog

namespace Talmud.ProduceLease
open Catalog
set_option autoImplicit false

/- Quantify independent installments by their two possible
   departures from the field and kind specified in the lease. -/
def assessment (via : Person) (field kind both count : Nat) :=
  via = «rabbi-yehudah-b-ilai» ∧ both ≤ field ∧ both ≤ kind ∧
    count + both = field + kind

theorem bounds (f k b n : Nat) (h : assessment «rabbi-yehudah-b-ilai» f k b n) :
    f ≤ n ∧ k ≤ n ∧ n ≤ f+k := by
  have := h.2
  omega

theorem attainable (f k n : Nat) :
    (∃ b, assessment «rabbi-yehudah-b-ilai» f k b n) ↔
      f ≤ n ∧ k ≤ n ∧ n ≤ f+k := by
  constructor
  · rintro ⟨b,h⟩
    exact bounds f k b n h
  · intro h
    exact ⟨f+k-n,rfl,by omega⟩

theorem undetermined (f k : Nat) :
    (∃ n m b c, assessment «rabbi-yehudah-b-ilai» f k b n ∧
      assessment «rabbi-yehudah-b-ilai» f k c m ∧ n ≠ m) ↔ f > 0 ∧ k > 0 := by
  constructor
  · rintro ⟨n,m,b,c,x,y,ne⟩
    have a := x.2
    have d := y.2
    omega
  · intro h
    exact ⟨f+k,f+k-1,0,1,⟨rfl,by omega⟩,⟨rfl,by omega⟩,by omega⟩

end Talmud.ProduceLease
