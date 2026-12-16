import VerifiedTalmud.Catalog
/-! 69b:13. The preceding baraita supposes a need of two shekels. With no remainder beneficiary, an explicit cap keeps the weekly amount at one. Ilfa asks who holds this view. An instruction preserving the balance for other heirs makes both formulations yield one shekel. The attribution in the answer follows on 70a. -/
namespace Talmud.IlfasQuestionAboutTheWeeklyAllowance
open Catalog

def words : List String := ["אמר", "ליה", "הא", "מני"]

abbrev weekly658 (explicitCap remainder : Bool) := if explicitCap || remainder then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «ilfa» then decide ((words.drop 0).take 2 = ["אמר", "ליה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ilfa» = true ∧
     (words.drop 0).take 4 = ["אמר", "ליה", "הא", "מני"]) ∧
    (weekly658 c false = 1 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «ilfa» = true ∧
     (words.drop 0).take 4 = ["אמר", "ליה", "הא", "מני"]) ∧
    (weekly658 true r = weekly658 false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.IlfasQuestionAboutTheWeeklyAllowance
