import VerifiedTalmud.Catalog
/-! 5a:13. The flags mark an admission of the claimed kind and holding like Rabban Gamliel. The mishna’s first view exempts an admission of another kind. He rejects the rule that only an admission of the claimed kind obliges an oath and follows Rabban Gamliel, who obliges it. Rabban Gamliel is not named because the abbreviation does not settle which one. -/
namespace Talmud.WheatClaimedBarleyAdmitted
open Catalog

def words : List String := ["ואידך", "מודה", "ממין", "הטענה", "לית", "ליה", "וסבר", "ליה", "כר\"ג", "דתנן", "טענו", "חטין", "והודה", "לו", "בשעורין", "פטור", "ור\"ג", "מחייב:"]

abbrev oathOwed (sameKind likeRabbanGamliel : Bool) : Bool := sameKind || likeRabbanGamliel

theorem textualCase  :
    ((words.drop 10).take 6 = ["טענו", "חטין", "והודה", "לו", "בשעורין", "פטור"]) ∧
    (oathOwed false false = false ∧ oathOwed true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 0).take 6 = ["ואידך", "מודה", "ממין", "הטענה", "לית", "ליה"]) ∧
    (oathOwed s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WheatClaimedBarleyAdmitted
