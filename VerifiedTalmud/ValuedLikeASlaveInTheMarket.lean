import VerifiedTalmud.Catalog
/-! 15a:8. The first flag marks a vow of “my value”, the second that a person is assessed as a slave, and a slave is likened to land. A fixed valuation vow (erekh) needs no assessment. He is priced as a slave sold in the market; without that likeness to land the panel rule would not follow. -/
namespace Talmud.ValuedLikeASlaveInTheMarket
open Catalog

def words : List String := ["ואדם", "כיוצא", "בהן:", "אדם", "מי", "קדוש", "אמר", "ר'", "אבהו", "באומר", "דמי", "עלי", "דתניא", "האומר", "דמי", "עלי", "שמין", "אותו", "כעבד", "הנמכר", "בשוק", "ועבד", "אתקש", "לקרקעות"]

abbrev valuedLikeLand (saysMyValue slaveLike : Bool) : Bool := saysMyValue && slaveLike

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 7).take 2 = ["ר'", "אבהו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 3 = ["באומר", "דמי", "עלי"]) ∧
    (valuedLikeLand true true = true ∧ valuedLikeLand false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 16).take 5 = ["שמין", "אותו", "כעבד", "הנמכר", "בשוק"]) ∧
    (valuedLikeLand v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ValuedLikeASlaveInTheMarket
