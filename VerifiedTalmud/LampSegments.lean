import VerifiedTalmud.Catalog
/-! 6:7:2. SOURCE Abba bar Mamal’s jointed lamp. MODELING counts of identical sections with a positive partial admission. -/
namespace Talmud.LampSegments
open Catalog

def partialClaim (p : Person) (asked admits : Nat) :=
  p = «rebbi-abba-b-rebbi-mamal» ∧ 0 < admits ∧ admits < asked

theorem decompose (a n : Nat) : partialClaim «rebbi-abba-b-rebbi-mamal» n a ↔
    0 < a ∧ ∃ extra, 0 < extra ∧ n = a + extra := by
  simp only [partialClaim,true_and]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h,n-a,by omega,by omega⟩
  · rintro ⟨h,x,e,k⟩
    omega

theorem least (n : Nat) : (∃ a, partialClaim «rebbi-abba-b-rebbi-mamal» n a) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨a,_,h,e⟩
    omega
  · intro h
    exact ⟨1,rfl,by decide,by omega⟩

end Talmud.LampSegments
