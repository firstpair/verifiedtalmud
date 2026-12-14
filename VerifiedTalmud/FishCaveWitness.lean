import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 121a:15-16. Rabbi’s story of the returning fisherman challenges inference from waiting, with a rarity qualification for bounded water.
MODEL: Model a sufficient evidentiary route by the waiting condition and bounded water. Compare additionally discounting rare refuges with requiring their absence. No determination of any actual death is made.
-/
namespace Talmud.FishCaveWitness
open Catalog

def test (v : Person) (b r t d : Prop) := v=«rabi» ∧ (b ∧ t ∧ (¬r ∨ d))

theorem criterion (b r t : Prop) :
    test «rabi» b r t True ∧ ¬test «rabi» b r t False ↔ b ∧ r ∧ t := by
  simp [test] at * <;> grind

theorem boundary (b r t d : Prop) (h : test «rabi» b r t d) :
    test «rabi» b (¬r) t d ↔ d := by
  simp [test] at * <;> grind

end Talmud.FishCaveWitness
