import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 22a:8-9. Abaye raises two possible additional grounds and Rav Ashi raises another.
MODEL: Count independently applicable proposed additions, up to two for the first question and one for the second. Do not assume simultaneous occurrence.
-/
namespace Talmud.ProposedAdditionalCounts
open Catalog

def test (v w : Person) (a b t : Nat) := v=«abaye» ∧ w=«rav-ashi» ∧ (a≤2 ∧ b≤1 ∧ t=a+b)

theorem criterion (a b t : Nat) (q : test «abaye» «rav-ashi» a b t) :
    t≤3 ∧ (t=3 ↔ a=2 ∧ b=1) := by
  simp [test,«abaye»,«rav-ashi»] at * <;> grind

theorem boundary (a b t : Nat) (q : test «abaye» «rav-ashi» a b t) (h : 2≤t) :
    0<a ∧ (b=0 → a=2) := by
  simp [test,«abaye»,«rav-ashi»] at * <;> grind

end Talmud.ProposedAdditionalCounts
