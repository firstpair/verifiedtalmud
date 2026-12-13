import VerifiedTalmud.Catalog

namespace Talmud.ConcentrationReports
open Catalog

/- SOURCE: Berakhot 13b:3–13.
MODELING: Compare the first-paragraph intent rule reported by Johanan in the alternate tradition and Rava’s adoption of Meir’s first-verse rule. Assume complete ordered recitation and test intent alone. -/

def satisfies (p : Person) verse (rest : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (verse ∧ rest)) ∨ (p=rava ∧ (verse))

theorem contrast verse (rest : Prop) : satisfies rava verse rest ∧ ¬satisfies «rabbi-yochanan-b-napacha» verse rest ↔ verse ∧ ¬rest := by
  have ne : «rabbi-yochanan-b-napacha» ≠ rava := by decide
  unfold satisfies; grind

theorem intersection verse (rest : Prop) : ¬satisfies «rabbi-yochanan-b-napacha» verse rest ∧ ¬satisfies rava verse rest ↔ ¬verse := by
  have ne : «rabbi-yochanan-b-napacha» ≠ rava := by decide
  unfold satisfies; grind

end Talmud.ConcentrationReports
