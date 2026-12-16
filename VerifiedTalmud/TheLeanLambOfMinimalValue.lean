import VerifiedTalmud.Catalog
/-! 11a:3. The first concerns very low value and the second physical leanness. Both features occur in the example. The admitted case of the lean lamb worth one ma’a for redemption of a firstborn donkey defeats both exclusions. -/
namespace Talmud.TheLeanLambOfMinimalValue
open Catalog

def words : List String := ["פשיטא", "מהו", "דתימא", "כולי", "האי", "לא", "אי", "נמי", "פטרוזא", "לא", "קמ\"ל"]

abbrev objections390 (low lean : Bool) := [low,lean]
abbrev admitted390 := [(true,true)]

theorem textualCase  :
    ((words.drop 1).take 5 = ["מהו", "דתימא", "כולי", "האי", "לא"] ∧
     (words.drop 6).take 4 = ["אי", "נמי", "פטרוזא", "לא"]) ∧
    (objections390 true true = [true,true]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["אי", "נמי", "פטרוזא", "לא", "קמ\"ל"]) ∧
    (∃ x ∈ admitted390, x.1 = true ∧ x.2 = true) := by
  refine ⟨by decide, ?_⟩
  exact ⟨(true,true), by decide, rfl, rfl⟩

end Talmud.TheLeanLambOfMinimalValue
