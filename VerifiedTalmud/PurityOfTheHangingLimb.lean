import VerifiedTalmud.Catalog
/-! 129a:14. For the hanging limb after death, model only impurity as a limb from the living animal or from its carcass. Test the premise of the ensuing dilemma. Each alternative would activate one source of impurity. -/
namespace Talmud.PurityOfTheHangingLimb
open Catalog

def words : List String := ["ר\"ש", "מטהר:"]

abbrev pureLimb (living carcass : Bool) := !living && !carcass

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (l c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 2 = ["ר\"ש", "מטהר:"]) ∧
    (pureLimb l c = true ↔ l = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

theorem consequence (fallen : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 2 = ["ר\"ש", "מטהר:"]) ∧
    (pureLimb fallen (!fallen) = false) := by
  refine ⟨by decide, ?_⟩
  cases fallen <;> decide

end Talmud.PurityOfTheHangingLimb
