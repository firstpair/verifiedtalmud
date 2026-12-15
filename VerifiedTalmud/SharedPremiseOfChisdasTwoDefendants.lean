import VerifiedTalmud.Catalog
/-! 115a:5. Use the aligned explanation of Hisda’s shared premise in Rav Yosef’s proposed reconciliation. The claim may be made against either party. Compare the shared premise with the thief-only baseline in the surrounding discussion. This is the proposed reconciliation before the objection. -/
namespace Talmud.SharedPremiseOfChisdasTwoDefendants
open Catalog

def words : List String := ["ותרוייהו", "אית", "להו", "דרב", "חסדא"]

abbrev teacher := «rav-chisda»
inductive Defendant where | thief | purchaser deriving DecidableEq
abbrev available (despaired : Bool) (d : Defendant) := d = .thief ∨ despaired = false

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 2 = ["דרב", "חסדא"]) else
  false

theorem textualCase (d : Defendant) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["ותרוייהו", "אית", "להו", "דרב", "חסדא"]) ∧
    (teacher = «rav-chisda» ∧ available false d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Defendant) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 1).take 4 = ["אית", "להו", "דרב", "חסדא"]) ∧
    ((available false d ∧ ¬ available true d) ↔ d = .purchaser) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SharedPremiseOfChisdasTwoDefendants
