import VerifiedTalmud.Catalog
/-! 20a:14. Abaye’s argument takes association with a vow as the starting case. The corresponding statement about an oath follows. Track what follows by this route alone. The model makes no claim that an oath cannot be established on other grounds. -/
namespace Talmud.AbayesAnalogyBetweenVowsAndOaths
open Catalog

def words : List String := ["בשלמא", "לאביי", "מדמתפיס", "בנדר", "נדר", "מתפיס", "בשבועה", "שבועה"]

abbrev teacher := «abaye»
abbrev carries (vow analogy : Bool) := vow && analogy

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["לאביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 8 = ["בשלמא", "לאביי", "מדמתפיס", "בנדר", "נדר", "מתפיס", "בשבועה", "שבועה"]) ∧
    (teacher = «abaye» ∧ words.drop 3 = ["בנדר","נדר","מתפיס","בשבועה","שבועה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 6 = ["מדמתפיס", "בנדר", "נדר", "מתפיס", "בשבועה", "שבועה"]) ∧
    (carries v true ≠ carries v false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.AbayesAnalogyBetweenVowsAndOaths
