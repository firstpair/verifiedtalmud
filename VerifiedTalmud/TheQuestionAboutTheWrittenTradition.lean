import VerifiedTalmud.Catalog
/-! 7b:20. Represent the question about Rabbi Yehuda HaNasi by a choice between written and pronounced readings when they diverge. Leave the answer open. Assume the two readings each supply one Boolean consequence. Compare the outcomes under both possible answers. -/
namespace Talmud.TheQuestionAboutTheWrittenTradition
open Catalog

def words : List String := ["ורבי", "יש", "אם", "למסורת", "סבירא", "ליה"]

inductive Reading where | written | spoken deriving DecidableEq
abbrev chosen (writtenAuthority : Bool) := if writtenAuthority then Reading.written else .spoken

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["ורבי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 4 = ["ורבי", "יש", "אם", "למסורת"]) ∧
    (chosen a = .written ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 2 = ["סבירא", "ליה"]) ∧
    ((if chosen true = .written then w else s) ≠ (if chosen false = .written then w else s) ↔ w ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.TheQuestionAboutTheWrittenTradition
