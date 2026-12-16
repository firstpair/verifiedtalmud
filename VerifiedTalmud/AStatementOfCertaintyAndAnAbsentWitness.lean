import VerifiedTalmud.Catalog
/-! 2b:11. In this case the relevant statement is certain denial of contact. If available it suffices without the alternative evidence of supervision. A statement cannot supply the missing evidence in the speaker’s absence. The proposed explanation then turns on supervision. -/
namespace Talmud.AStatementOfCertaintyAndAnAbsentWitness
open Catalog

def words : List String := ["ואלא", "אטמא", "במוקדשים", "בברי", "לי", "סגי", "דליתיה", "קמן", "דנשייליה"]

abbrev evidence128 (present certain supervised : Bool) := (present && certain) || supervised

theorem textualCase (s : Bool) :
    ((words.drop 0).take 6 = ["ואלא", "אטמא", "במוקדשים", "בברי", "לי", "סגי"]) ∧
    (evidence128 true true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c s : Bool) :
    ((words.drop 6).take 3 = ["דליתיה", "קמן", "דנשייליה"]) ∧
    (evidence128 false c s = s) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.AStatementOfCertaintyAndAnAbsentWitness
