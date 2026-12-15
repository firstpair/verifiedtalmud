import VerifiedTalmud.Catalog
/-! 78b:15. Read the four alternatives of the cited baraita before any qualifications in the answer. The common outcome is the duty to furnish a donkey. -/
namespace Talmud.FourFailuresOfTheRentedDonkey
open Catalog

def words : List String := ["מיתיבי", "השוכר", "את", "החמור", "והבריקה", "או", "שנשתטתה", "אומר", "לו", "הרי", "שלך", "לפניך", "מתה", "או", "שנעשית", "אנגריא", "חייב", "להעמיד", "לו", "חמור"]

inductive Event54 where | illness | madness | death | requisition deriving DecidableEq
open Event54
abbrev replace54 (e : Event54) := e = death ∨ e = requisition

theorem textualCase (e : Event54) :
    ((words.drop 4).take 8 = ["והבריקה", "או", "שנשתטתה", "אומר", "לו", "הרי", "שלך", "לפניך"]) ∧
    (¬ replace54 e ↔ e = illness ∨ e = madness) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 12).take 8 = ["מתה", "או", "שנעשית", "אנגריא", "חייב", "להעמיד", "לו", "חמור"]) ∧
    (death ≠ requisition ∧ replace54 death ∧ replace54 requisition) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourFailuresOfTheRentedDonkey
