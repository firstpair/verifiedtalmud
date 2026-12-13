import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 112a:2. Ḥelbo and Yose bar Ḥanina are among the visitors dividing the peach into equal shares for eating, relinquishment and animals.
MODEL: Count a divisible quantity in a common unit. Do not infer exact volume from the pot comparison.
-/
namespace Talmud.PeachThirds
open Catalog

def test (v : Person) (companion : Person) (total eaten free feed : Nat) := v=«rabbi-helbo» ∧ companion=«rabbi-yose-b-chanina» ∧ eaten=free ∧ free=feed ∧ total=eaten+free+feed

theorem criterion (t e f a : Nat) (h : test «rabbi-helbo» «rabbi-yose-b-chanina» t e f a) :
    t-e=2*f ∧ t%3=0 := by
  simp [test,«rabbi-helbo»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (t e f a x : Nat) (h : test «rabbi-helbo» «rabbi-yose-b-chanina» t e f a) :
    test «rabbi-helbo» «rabbi-yose-b-chanina» (t+x) (e+1) (f+1) (a+1) ↔ x=3 := by
  simp [test,«rabbi-helbo»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.PeachThirds
