import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 3:10:6. Rav Naḥman bar Yaakov gives his son an etrog and requests its return after acquisition and fulfillment.
MODEL: Test the sequence with ordered times, allowing acquisition and fulfillment together but placing return strictly after use. No general law of conditional gifts is assumed.
-/
namespace Talmud.EtrogReturnOrder
open Catalog

def test (v : Person) (acquire fulfill giveBack : Nat) := v=«rav-nachman-b-yaakov» ∧ acquire≤fulfill ∧ fulfill<giveBack

theorem criterion (a r : Nat) :
    (∃ f, test «rav-nachman-b-yaakov» a f r) ↔ a<r := by
  constructor
  · rintro ⟨f,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨a,by simp [test,h]⟩

theorem boundary (a f r k : Nat) (_h : test «rav-nachman-b-yaakov» a f r) :
    test «rav-nachman-b-yaakov» a (f+k) r ↔ k<r-f := by
  simp [test] at * <;> grind

end Talmud.EtrogReturnOrder
