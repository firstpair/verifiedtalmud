import VerifiedTalmud.Catalog
/-! 47a:3. The stated transaction uses money, yet lack of insistence on amount makes it resemble exchange. The fields record formal exchange and absence of insistence. An express exchange with insistence on equal value has the opposite pair of characteristics. The question leaves its legal classification open. -/
namespace Talmud.WhenThePartiesInsistOnEqualValue
open Catalog

def words : List String := ["פשיטא", "דמים", "ואין", "מקפיד", "עליהן", "הא", "קאמרינן", "דקני", "דכחליפין", "דמו", "חליפין", "ומקפיד", "עליהן", "מאי"]

abbrev analogy334 (exchange exacting : Bool) := (exchange, !exacting)

theorem textualCase  :
    ((words.drop 1).take 9 = ["דמים", "ואין", "מקפיד", "עליהן", "הא", "קאמרינן", "דקני", "דכחליפין", "דמו"]) ∧
    (analogy334 false false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["חליפין", "ומקפיד", "עליהן", "מאי"]) ∧
    (analogy334 true true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhenThePartiesInsistOnEqualValue
