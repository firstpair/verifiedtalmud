import VerifiedTalmud.Catalog

namespace Talmud.FirstLessonRetention
open Catalog

/- SOURCE: Avodah Zarah 19a:17.
MODELING: Represent Rav Dimi's parable as preserving an entire positive collection when its first member is secured. Failure to preserve all does not mean that none survives. -/

def parable (p : Person) (n k : Nat) (secured : Prop) := p=«rav-dimi» ∧ k≤n ∧ (secured ↔ k=n)

theorem singleLesson (retained : Nat) : parable «rav-dimi» 1 retained False → retained=0 := by
  unfold parable at *
  grind

theorem partialRetention (acquired : Nat) : 2≤acquired → parable «rav-dimi» acquired (acquired-1) False ∧ 0<acquired-1 := by
  unfold parable at *
  grind

end Talmud.FirstLessonRetention
