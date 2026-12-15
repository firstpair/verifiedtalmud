import VerifiedTalmud.Catalog
/-! 93b:11. Index the miller, baker and butcher by zero, one and two. Restrict the domain to the failures in the baraita. Assume liability for a failure in any of these three crafts under the stated analogy to paid custody. -/
namespace Talmud.ThreeCraftsAndPaidCustody
open Catalog

def words : List String := ["אלא", "הא", "רבן", "שמעון", "בן", "גמליאל", "דתניא", "המוליך", "חטין", "לטחון", "ולא", "לתתן", "ועשאן", "סובין", "או", "מורסן", "קמח", "לנחתום", "ואפאו", "פת", "ניפולין", "בהמה", "לטבח", "וניבלה", "חייב", "מפני", "שהוא", "כנושא", "שכר"]

inductive Failure where | bran | coarseBran | crumblingBread | carcass deriving DecidableEq
abbrev craft : Failure → Nat | .bran | .coarseBran => 0 | .crumblingBread => 1 | .carcass => 2
abbrev covered (f : Failure) := craft f ∈ [0,1,2]

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 2).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (f : Failure) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 9 = ["המוליך", "חטין", "לטחון", "ולא", "לתתן", "ועשאן", "סובין", "או", "מורסן"]) ∧
    (craft f = 0 ↔ f = .bran ∨ f = .coarseBran) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Failure) (liable : Failure → Prop) (rule : ∀ x, covered x → liable x) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 16).take 13 = ["קמח", "לנחתום", "ואפאו", "פת", "ניפולין", "בהמה", "לטבח", "וניבלה", "חייב", "מפני", "שהוא", "כנושא", "שכר"]) ∧
    (liable f) := by
  refine ⟨by decide, ?_⟩
  apply rule; cases f <;> decide

end Talmud.ThreeCraftsAndPaidCustody
