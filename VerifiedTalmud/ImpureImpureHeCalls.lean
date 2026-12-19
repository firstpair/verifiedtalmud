import VerifiedTalmud.Catalog
/-! 92b:1. Impure, impure. Yes. -/
namespace Talmud.ImpureImpureHeCalls
open Catalog

def words : List String := ["(ויקרא", "יג,", "מה)", "וטמא", "טמא", "יקרא"]

abbrev calls3629 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 2 = ["וטמא", "טמא"]) ∧
    (calls3629 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 1 = ["יקרא"]) ∧
    (calls3629 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureImpureHeCalls
