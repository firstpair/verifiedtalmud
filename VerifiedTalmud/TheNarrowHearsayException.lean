import VerifiedTalmud.Catalog
/-! 145b:1. Complete the school of Menashe’s teaching from 145a. For one witness reporting another’s words, the stated exception concerns testimony of a husband’s death for remarriage. Compare the limited exception with an unconditional bar on hearsay. This models only that objection to evidence. -/
namespace Talmud.TheNarrowHearsayException
open Catalog

def words : List String := ["אלא", "לעדות", "אשה", "בלבד"]

abbrev evidence264 (indirect remarriage : Bool) := !indirect || remarriage

theorem textualCase (r : Bool) :
    ((words.drop 0).take 4 = ["אלא", "לעדות", "אשה", "בלבד"]) ∧
    (evidence264 true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i r : Bool) :
    ((words.drop 1).take 3 = ["לעדות", "אשה", "בלבד"]) ∧
    (evidence264 i r ≠ (!i) ↔ i = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> decide

end Talmud.TheNarrowHearsayException
