import VerifiedTalmud.Catalog
/-! 62b:13. Read the opening formula as a common premise in this proposed reconciliation. Represent the historical dispute by an expectation of eventual return versus an incentive rationale. These are the two accounts in the passage. -/
namespace Talmud.OnePremiseAndTwoAccountsOfReturn
open Catalog

def words : List String := ["לא", "דכולי", "עלמא", "אית", "להו", "דשמואל", "אלא", "מאן", "דאמר", "ישתה", "סבר", "סוף", "סוף", "מיהדר", "הדר", "ואתי", "גביה", "לישתי", "חמרא", "כי", "היכי", "דלא", "ליכחוש", "ולמאן", "דאמר", "לא", "ישתה", "סבר", "ליהוי", "ליה", "צערא", "כי", "היכי", "דליהדר", "גביה:"]

abbrev agreement := words.take 6
abbrev permit (expectReturn encourageReturn : Bool) := expectReturn && !encourageReturn

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["לא", "דכולי", "עלמא", "אית", "להו", "דשמואל"]) ∧
    (agreement.drop 1 = ["דכולי","עלמא","אית","להו","דשמואל"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 10 = ["מאן", "דאמר", "ישתה", "סבר", "סוף", "סוף", "מיהדר", "הדר", "ואתי", "גביה"] ∧
     (words.drop 19).take 4 = ["כי", "היכי", "דלא", "ליכחוש"] ∧
     (words.drop 23).take 4 = ["ולמאן", "דאמר", "לא", "ישתה"] ∧
     (words.drop 31).take 4 = ["כי", "היכי", "דליהדר", "גביה:"]) ∧
    (permit e (!e) = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.OnePremiseAndTwoAccountsOfReturn
