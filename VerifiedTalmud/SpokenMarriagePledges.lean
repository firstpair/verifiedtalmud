import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 102b:2. Rav Giddel transmits Rav’s ruling that the two family pledges bind upon betrothal.
MODEL: Assume the stated agreement and subsequent betrothal. Test discharge of the two promises separately by contributions from the respective families without transfers.
-/
namespace Talmud.SpokenMarriagePledges
open Catalog

def test (v w : Person) (a b x y : Nat) := v=«rav-giddel» ∧ w=«rav» ∧ (a≤x ∧ b≤y)

theorem criterion (a b x y : Nat) (h : a+b=x+y) :
    test «rav-giddel» «rav» a b x y ↔ x=a ∧ y=b := by
  simp [test,«rav-giddel»,«rav»] at * <;> grind

theorem boundary (a b x y k : Nat) :
    test «rav-giddel» «rav» a b (x+k) (y+k) ↔ max (a-x) (b-y)≤k := by
  simp [test] <;> omega

end Talmud.SpokenMarriagePledges
