import VerifiedTalmud.Catalog
/-! 36b:4. Restrict the chain to the first three links. The final node is held fixed to end the traversal. The aligned reading identifies the intermediate concern as intermarriage and the following one as idolatry. -/
namespace Talmud.TheChainOfReasonsForBreadAndOil
open Catalog

def words : List String := ["אלא", "על", "פיתן", "ושמנן", "משום", "יינן", "ועל", "יינן", "משום", "בנותיהן", "ועל", "בנותיהן", "משום", "דבר", "אחר", "ועל", "דבר", "אחר", "משום", "ד\"א"]

inductive Step where | bread | oil | wine | marriage | idolatry deriving DecidableEq
abbrev reason : Step → Step | .bread | .oil => .wine | .wine => .marriage | .marriage | .idolatry => .idolatry

theorem textualCase (s : Step) :
    ((words.drop 1).take 5 = ["על", "פיתן", "ושמנן", "משום", "יינן"]) ∧
    (reason s = .wine ↔ s = .bread ∨ s = .oil) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 6).take 9 = ["ועל", "יינן", "משום", "בנותיהן", "ועל", "בנותיהן", "משום", "דבר", "אחר"]) ∧
    (reason (reason .bread) = .marriage ∧ reason (reason (reason .bread)) = .idolatry) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheChainOfReasonsForBreadAndOil
