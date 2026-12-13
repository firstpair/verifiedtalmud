import VerifiedTalmud.Catalog
/-! 1:4:1–3. Compare the first four fruit names under two pairings or one class. The second group of the Mishnah is outside this model. -/
namespace Talmud.PairOrClass
open Catalog

inductive Fruit where | pear | krustamel | quince | sorb deriving DecidableEq
def group : Fruit → Bool
  | .pear | .krustamel => false
  | .quince | .sorb => true
def together (p : Person) (a b : Fruit) := p = «rav» ∨ (p = «rabbi-yehoshua-b-levi» ∧ group a = group b)
theorem narrower (a b : Fruit) :
    (together «rav» a b ∧ ¬ together «rabbi-yehoshua-b-levi» a b) ↔ group a ≠ group b := by
  have h : «rabbi-yehoshua-b-levi» ≠ «rav» := by decide
  simp [together,h]
theorem witness (f : Fruit) : ∃ g, together «rav» f g ∧ ¬ together «rabbi-yehoshua-b-levi» f g := by
  cases f
  · exact ⟨.quince,(narrower _ _).mpr (by decide)⟩
  · exact ⟨.quince,(narrower _ _).mpr (by decide)⟩
  · exact ⟨.pear,(narrower _ _).mpr (by decide)⟩
  · exact ⟨.pear,(narrower _ _).mpr (by decide)⟩

end Talmud.PairOrClass
