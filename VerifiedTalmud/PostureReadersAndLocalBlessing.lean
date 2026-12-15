import VerifiedTalmud.Catalog
/-! 21a:10. Accepted denotes coverage by the listed alternatives. Leave larger groups unclassified. Compare the blessing instruction for one standing reader and two seated readers. -/
namespace Talmud.PostureReadersAndLocalBlessing
open Catalog

def words : List String := ["מתני׳", "הקורא", "את", "המגילה", "עומד", "ויושב", "קראה", "אחד", "קראוה", "שנים", "יצאו", "מקום", "שנהגו", "לברך", "יברך", "ושלא", "לברך", "לא", "יברך"]

abbrev accepted (_standing : Bool) (readers : Nat) : Prop := readers = 1 ∨ readers = 2
abbrev blessing (custom : Bool) (_standing : Bool) (_readers : Nat) := custom

theorem textualCase (n : Nat) :
    ((words.drop 1).take 10 = ["הקורא", "את", "המגילה", "עומד", "ויושב", "קראה", "אחד", "קראוה", "שנים", "יצאו"]) ∧
    (accepted true n ↔ accepted false n ∧ 0 < n ∧ n ≤ 2) := by
  refine ⟨by decide, ?_⟩
  unfold accepted
  omega

theorem consequence (c d : Bool) :
    ((words.drop 11).take 8 = ["מקום", "שנהגו", "לברך", "יברך", "ושלא", "לברך", "לא", "יברך"]) ∧
    (blessing c true 1 = blessing d false 2 ↔ c = d) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.PostureReadersAndLocalBlessing
