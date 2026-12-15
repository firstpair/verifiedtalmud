import VerifiedTalmud.Catalog
/-! 115a:21. The Sages applied the market regulation in all these cases, so the owner repays the buyer’s price, except where the thief gave the item to pay a debt. Where the thief gave it to settle a purchase on credit. The first flag marks payment of a debt, the second payment of credit; either removes the regulation. -/
namespace Talmud.MarketRegulationExceptForDebts
open Catalog

def words : List String := ["והלכתא", "בכולהו", "עשו", "בו", "תקנת", "השוק", "לבר", "מגנב", "ופרע", "בחובו", "גנב", "ופרע", "בהיקיפו:"]

abbrev marketRule (paidDebt paidCredit : Bool) : Bool := !paidDebt && !paidCredit

theorem textualCase  :
    ((words.drop 2).take 8 = ["עשו", "בו", "תקנת", "השוק", "לבר", "מגנב", "ופרע", "בחובו"]) ∧
    (marketRule false false = true ∧ marketRule true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c d : Bool) :
    ((words.drop 10).take 2 = ["גנב", "ופרע"]) ∧
    (marketRule true c = false ∧ marketRule d true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.MarketRegulationExceptForDebts
