import VerifiedTalmud.Catalog
/-! 89a:17. The sentence continues on 89b. The school of Rav reads separate domains as restricting even the four-cubit allowance to one roof. Under that restrictive reading, splitting a positive distance across both roofs fails even below the total limit. This models only the four-cubit allowance. -/
namespace Talmud.SeparateRoofsAndTheFourCubitAllowance
open Catalog

def words : List String := ["תנן", "וחכמים", "אומרים", "כל", "אחד", "ואחד"]

abbrev confined168 (first second : Nat) := first + second ≤ 4 ∧ (first = 0 ∨ second = 0)

theorem textualCase  :
    ((words.drop 0).take 6 = ["תנן", "וחכמים", "אומרים", "כל", "אחד", "ואחד"]) ∧
    (2+2 = 4 ∧ ¬ confined168 2 2 ∧ confined168 4 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    ((words.drop 1).take 5 = ["וחכמים", "אומרים", "כל", "אחד", "ואחד"]) ∧
    (a+b ≤ 4 → (¬ confined168 a b ↔ 0 < a ∧ 0 < b)) := by
  refine ⟨by decide, ?_⟩
  unfold confined168
  omega

end Talmud.SeparateRoofsAndTheFourCubitAllowance
