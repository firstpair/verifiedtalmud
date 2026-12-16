import VerifiedTalmud.Catalog
/-! 23b:11. The question compares his own positions in the two cases under a proposed common reading of acquisition. The first Boolean represents the earlier position. Even opposite answers by the two schools leave both consistent if each retains its own answer. The baraita follows on 24a. -/
namespace Talmud.TwoInternalChallenges
open Catalog

def words : List String := ["ורמי", "דרבי", "מאיר", "אדרבי", "מאיר", "ורמי", "דרבנן", "אדרבנן", "דתניא"]

abbrev conflict135 (earlier later : Bool) := earlier != later

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["דרבי", "מאיר"]) else
  false

theorem textualCase (m n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["ורמי", "דרבי", "מאיר", "אדרבי", "מאיר"]) ∧
    (conflict135 m n = true ↔ m ≠ n) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases n <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 3 = ["ורמי", "דרבנן", "אדרבנן"]) ∧
    (conflict135 m m = false ∧ conflict135 (!m) (!m) = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoInternalChallenges
