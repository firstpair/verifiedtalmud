import VerifiedTalmud.Catalog
/-! 23a:11. The flags record that the father is guarantor of the contract and that the son has divorced her. Rav Huna son of Moshe bar Atzrei is not linked. The flags record the divorce and the remarriage that follows the payment. -/
namespace Talmud.GuarantorForTheDaughterInLaw
open Catalog

def words : List String := ["וכן", "היה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "וכו':", "משה", "בר", "עצרי", "ערבא", "דכלתיה", "הוה", "ורב", "הונא", "בריה", "צורבא", "מרבנן", "הוה", "ודחיקא", "ליה", "מילתא", "אמר", "אביי", "ליכא", "דנסבי", "עצה", "לרב", "הונא", "דליגרש", "לדביתהו", "ותיתבע", "כתובתה", "מאבוה", "ולהדרה", "מיהדרי"]

abbrev claimOnFather (fatherIsGuarantor divorced : Bool) := fatherIsGuarantor && divorced
abbrev collusion (divorced remarried : Bool) := divorced && remarried

def inPassage (p : Person) : Bool :=
  if p = «moshe-b-atzrei» then decide ((words.drop 8).take 3 = ["משה", "בר", "עצרי"]) else
  if p = «abaye» then decide ((words.drop 23).take 2 = ["אמר", "אביי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 2).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (g d : Bool) :
    (inPassage «moshe-b-atzrei» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 32).take 3 = ["ותיתבע", "כתובתה", "מאבוה"]) ∧
    (claimOnFather g d = true ↔ g = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

theorem consequence (d r : Bool) :
    (inPassage «moshe-b-atzrei» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 35).take 2 = ["ולהדרה", "מיהדרי"]) ∧
    (collusion d r = true ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.GuarantorForTheDaughterInLaw
