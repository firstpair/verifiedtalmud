import VerifiedTalmud.Catalog
/-! 25b:22. The passage first proposes that Abaye retracted the earlier view. The first four tokens express that resolution. The final two words introduce another answer. That answer itself is beyond the paragraph, so the model leaves its content open. -/
namespace Talmud.AbayeRetractsOrAnotherAnswer
open Catalog

def words : List String := ["הדר", "ביה", "אביי", "מההיא", "ואיבעית", "אימא"]

abbrev firstAnswer := words.take 4
abbrev transition := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["הדר", "ביה", "אביי", "מההיא"]) ∧
    (firstAnswer = ["הדר","ביה","אביי","מההיא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 2 = ["ואיבעית", "אימא"]) ∧
    (transition = ["ואיבעית","אימא"] ∧ words.drop 6 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeRetractsOrAnotherAnswer
