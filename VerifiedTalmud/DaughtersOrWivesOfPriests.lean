import VerifiedTalmud.Catalog
/-! 35a:8. Compare coverage of the two proposed wordings in this case. The revised wording includes an Israelite daughter married to a priest. A priest’s daughter married to an Israelite falls outside the revised description. This explains the renewed objection without deciding her eventual status. -/
namespace Talmud.DaughtersOrWivesOfPriests
open Catalog

def words : List String := ["ואם", "היו", "כהנות", "כו':", "כהנות", "אין", "ישראלית", "לא", "אימא", "אם", "היו", "נשי", "כהנים", "נשי", "כהנים", "אין", "נשי", "ישראלים", "לא"]

abbrev byBirth312 (daughter wife : Bool) := (daughter, wife).1
abbrev byMarriage312 (daughter wife : Bool) := (daughter, wife).2

theorem textualCase (d w : Bool) :
    ((words.drop 4).take 4 = ["כהנות", "אין", "ישראלית", "לא"] ∧
     (words.drop 8).take 5 = ["אימא", "אם", "היו", "נשי", "כהנים"]) ∧
    ((byMarriage312 d w = true ∧ byBirth312 d w = false) ↔ d = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

theorem consequence (d w : Bool) :
    ((words.drop 13).take 6 = ["נשי", "כהנים", "אין", "נשי", "ישראלים", "לא"]) ∧
    ((byBirth312 d w = true ∧ byMarriage312 d w = false) ↔ d = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

end Talmud.DaughtersOrWivesOfPriests
