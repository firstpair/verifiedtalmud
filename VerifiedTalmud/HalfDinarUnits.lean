import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 37a:3. Huna’s award in the incident of Ḥanan is half a dinar.
MODEL: Arithmetic of independent half-dinar obligations, assuming tender in whole dinars at face value without change. No conclusion about valuation of a damaged coin.
-/
namespace Talmud.HalfDinarUnits
open Catalog

def exactTender (v : Person) (charges coins : Nat) :=
  v=«rav-huna» ∧ 2*coins=charges

theorem parity (n : Nat) :
    (∃ c, exactTender «rav-huna» n c) ↔ n%2=0 := by
  constructor
  · rintro ⟨c,h⟩; unfold exactTender at h; omega
  · intro h; exact ⟨n/2,rfl,by omega⟩

theorem pool (a b : Nat) (h : ¬∃ c, exactTender «rav-huna» a c) (k : ¬∃ c, exactTender «rav-huna» b c) :
    exactTender «rav-huna» (a+b) (a/2+b/2+1) := by
  rw [parity] at h k; simp [exactTender]; omega

end Talmud.HalfDinarUnits
