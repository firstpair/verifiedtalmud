import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 79a:10-11. The Gemara links Solomon’s two work groups to a census. It challenges inferring identity from work alone.
MODEL: Use the abbreviated cited figures in thousands for the two groups only. Test for overlap and missing assignments without inferring lineage.
-/
namespace Talmud.SolomonWorkforce
open Catalog

def test (v : Person) (overlap missing assigned : Nat) := v=«king-solomon» ∧ overlap≤70 ∧ assigned+overlap=70+80 ∧ assigned+missing=150

theorem criterion (o m a : Nat) (h : test «king-solomon» o m a) :
    o=m ∧ (a=150 ↔ o=0) := by
  simp [test] at * <;> grind

theorem boundary (o m a : Nat) (h : test «king-solomon» o m a) :
    80≤a ∧ a≤150 ∧ (a=80 ↔ m=70) := by
  simp [test] at * <;> grind

end Talmud.SolomonWorkforce
