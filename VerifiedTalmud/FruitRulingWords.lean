import VerifiedTalmud.Catalog
import VerifiedTalmud.JuiceParallel
/-! 120b:14. Use the independent transcription in JuiceParallel to recover the clause boundaries. -/
namespace Talmud.FruitRulingWords
open Catalog

open JuiceParallel
theorem divide : outcome hul «rabbi-eliezer-b-hyrcanus» = ["מחייב","קרן","וחומש"] ∧ outcome hul «rabbi-yehoshua-b-hananyah» = ["פוטר"] := by
  rw [← (stable «rabbi-eliezer-b-hyrcanus»).1, ← (stable «rabbi-yehoshua-b-hananyah»).1]
  exact variants.2
theorem distinct (p : Person) :
    (outcome hul p).length = 1 ↔ p = «rabbi-yehoshua-b-hananyah» := by
  have h : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  by_cases e : p = «rabbi-eliezer-b-hyrcanus»
  · subst p; simp [divide.1,h]
  by_cases y : p = «rabbi-yehoshua-b-hananyah»
  · subst p; simp [divide.2]
  simp [outcome,e,y]

end Talmud.FruitRulingWords
