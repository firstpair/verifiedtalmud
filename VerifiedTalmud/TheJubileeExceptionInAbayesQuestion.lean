import VerifiedTalmud.Catalog
/-! 139b:1. The list begun by Abaye at 139a ends here with a husband inheriting from his wife. Use the inference explained in the aligned continuation and assume the ordinary purchase rule has no exception. Test the argument by allowing an exception. Nonreturn alone would then be consistent with a purchaser classification. This does not decide the ensuing discussion. -/
namespace Talmud.TheJubileeExceptionInAbayesQuestion
open Catalog

def words : List String := ["והיורש", "את", "אשתו"]

abbrev consistent1552 (buyer exception returns : Bool) := (buyer && !exception) = true → returns = true
def inPassage (p : Person) : Bool := [«abaye»].contains p

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["והיורש", "את", "אשתו"]) ∧
    (consistent1552 b false false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (e : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["והיורש", "את", "אשתו"]) ∧
    (consistent1552 true e false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheJubileeExceptionInAbayesQuestion
