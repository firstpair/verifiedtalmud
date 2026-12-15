import VerifiedTalmud.Catalog
/-! 83b:16. Separate the named body parts in the question from the wording of this verse excerpt. Check the entry phrase and the immediately following directive without extending the quotation. -/
namespace Talmud.HandsFeetAndTheWashingCitation
open Catalog

def words : List String := ["ושלא", "רחוץ", "ידים", "ורגלים", "מנלן", "דכתיב", "(שמות", "ל,", "כ)", "בבאם", "אל", "אהל", "מועד", "ירחצו", "מים", "ולא", "ימותו:"]

abbrev addressed := (words.drop 2).take 2
abbrev verse := words.drop 9

theorem textualCase  :
    ((words.drop 0).take 5 = ["ושלא", "רחוץ", "ידים", "ורגלים", "מנלן"]) ∧
    (addressed = ["ידים","ורגלים"] ∧ addressed.all (fun w => !verse.contains w) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["בבאם", "אל", "אהל", "מועד", "ירחצו", "מים", "ולא", "ימותו:"]) ∧
    (verse.take 4 = ["בבאם","אל","אהל","מועד"] ∧ (verse.drop 4).take 2 = ["ירחצו","מים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandsFeetAndTheWashingCitation
