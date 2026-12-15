import VerifiedTalmud.Catalog
/-! 24a:18. The aligned reading expands Shimon’s name. The ordered pair records entry into the field and payment to the treasury at Jubilee. Test any common truth value for both events in the stated case. -/
namespace Talmud.ShmuelFollowsShimonOnEntryWithoutPayment
open Catalog

def words : List String := ["שמואל", "כר\"ש", "סבירא", "ליה", "דאמר", "נכנסין", "ולא", "נותנין"]

abbrev priestOutcome := (true,false)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["כר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["שמואל", "כר\"ש", "סבירא", "ליה"] ∧
     (words.drop 5).take 3 = ["נכנסין", "ולא", "נותנין"]) ∧
    (priestOutcome.1 = true ∧ priestOutcome.2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 3 = ["נכנסין", "ולא", "נותנין"]) ∧
    (priestOutcome ≠ (v,v)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ShmuelFollowsShimonOnEntryWithoutPayment
