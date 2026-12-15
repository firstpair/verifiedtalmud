import VerifiedTalmud.Catalog
/-! 51b:11. The flags mark that the verbal analogy “empty” applies and that the father died before paying. As heirs are liable for the festival offering, so they are liable for redemption: once the father died, the analogy obligates them. The flag marks the source. Rav Dimi says it in the name of Rabbi Yonatan,. -/
namespace Talmud.HeirsRedeemTheFirstbornAsTheyAppear
open Catalog

def words : List String := ["רב", "דימי", "א\"ר", "יונתן", "וכל", "בכור", "בניך", "תפדה", "ולא", "יראו", "פני", "ריקם", "מה", "להלן", "יורשין", "חייבין", "אף", "כאן", "יורשין", "חייבין:"]

abbrev heirsLiable (analogy fatherDied : Bool) : Bool := analogy && fatherDied || !fatherDied
abbrev reportedBy (direct : Bool) : Person := if direct then «rabbi-yonatan» else «rav-dimi»

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 0).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 3).take 1 = ["יונתן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 12).take 7 = ["מה", "להלן", "יורשין", "חייבין", "אף", "כאן", "יורשין"]) ∧
    (heirsLiable a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 0).take 4 = ["רב", "דימי", "א\"ר", "יונתן"]) ∧
    (reportedBy true = «rabbi-yonatan» ∧ reportedBy false = «rav-dimi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeirsRedeemTheFirstbornAsTheyAppear
