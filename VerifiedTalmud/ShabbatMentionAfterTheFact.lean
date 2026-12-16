import VerifiedTalmud.Catalog
/-! 48b:4. Before recitation both prescribe the third blessing. Restrict alternatives to the positions under discussion. After inadvertent mention elsewhere the first tanna accepts it while the Sages require the third blessing. -/
namespace Talmud.ShabbatMentionAfterTheFact
open Catalog

def words : List String := ["חכמים", "היינו", "תנא", "קמא", "איכא", "בינייהו", "דיעבד:"]

abbrev counts554 (sages after third : Bool) := third || (after && !sages)

theorem textualCase (t : Bool) :
    ((words.drop 0).take 4 = ["חכמים", "היינו", "תנא", "קמא"]) ∧
    (counts554 true false t = counts554 false false t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 4).take 3 = ["איכא", "בינייהו", "דיעבד:"]) ∧
    (counts554 true true t ≠ counts554 false true t ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ShabbatMentionAfterTheFact
