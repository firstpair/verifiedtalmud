import VerifiedTalmud.Catalog

namespace Talmud.PortWine
open Catalog

/- SOURCE: Bava Batra 98a:10–12.
MODELING: Venture destined for Vol Shefat before arrival. The second version is anonymous. Mixed portfolios below add independent losses, without assuming how a single combined event is treated. -/

def reported (speaker listener : Person) (price _sour share : Nat) :=
  speaker = «rav-hillel» ∧ listener = «rav-ashi» ∧ share = price
def alternate (price sour share : Nat) := share = price + sour

theorem coincide (p s : Nat) :
    (∃ x, reported «rav-hillel» «rav-ashi» p s x ∧ alternate p s x) ↔ s = 0 := by
  simp [reported,alternate]

theorem inferLoss (a b : Nat) :
    (∃ p s, reported «rav-hillel» «rav-ashi» p s a ∧ alternate p s b) ↔ a ≤ b := by
  constructor
  · rintro ⟨p,s,⟨_,_,e⟩,h⟩
    unfold alternate at h
    omega
  · intro h
    exact ⟨a,b-a,⟨rfl,rfl,rfl⟩,show b = a + (b-a) by omega⟩

theorem identify {p s a b : Nat}
    (h : reported «rav-hillel» «rav-ashi» p s a) (k : alternate p s b) :
    b-a = s ∧ (a < b ↔ 0 < s) := by
  unfold reported at h
  unfold alternate at k
  omega

end Talmud.PortWine
