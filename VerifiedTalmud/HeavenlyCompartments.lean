import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 6a:23-25. Aḥa son of Rava asks Rav Ashi about the remaining compartments. The resolution pairs two sets of verses and leaves two singles.
MODEL: Use six verses and four nonempty compartments. First assume at most two verses in each, then test the need for that assumption.
-/
namespace Talmud.HeavenlyCompartments
open Catalog

def test (v : Person) (respondent : Person) (single paired triple : Nat) := v=«rav-aha-b-rava» ∧ respondent=«rav-ashi» ∧ single+paired+triple=4 ∧ single+2*paired+3*triple=6

theorem criterion (s p t : Nat) (_h : test «rav-aha-b-rava» «rav-ashi» s p t) :
    t=0 ↔ s=2 ∧ p=2 := by
  simp [test,«rav-aha-b-rava»,«rav-ashi»] at * <;> grind

theorem boundary (s p t : Nat) :
    test «rav-aha-b-rava» «rav-ashi» s p t ∧ t>0 ↔ s=3 ∧ p=0 ∧ t=1 := by
  simp [test,«rav-aha-b-rava»,«rav-ashi»] at * <;> grind

end Talmud.HeavenlyCompartments
