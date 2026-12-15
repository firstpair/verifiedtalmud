import VerifiedTalmud.Catalog
/-! 75a:1–2. Separate the admission itself from its effectiveness as a judicial admission. Treat the baraita as an objection before any reconciliation. -/
namespace Talmud.TheCourtSettingOfTheAdmission
open Catalog

def paragraph1 : List String := ["שלא", "בבית", "דין", "הוה", "קאי"]
def paragraph2 : List String := ["והתניא", "אמר", "לו", "אין", "בדבריך", "כלום", "שכבר", "הודית"]

def words : List String := paragraph1 ++ paragraph2
abbrev formal (admitted court : Bool) := admitted && court
abbrev unqualified (admitted : Bool) := admitted

theorem textualCase (a : Bool) :
    ((words.drop 0).take 5 = ["שלא", "בבית", "דין", "הוה", "קאי"]) ∧
    (formal a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a c : Bool) :
    ((words.drop 8).take 5 = ["אין", "בדבריך", "כלום", "שכבר", "הודית"]) ∧
    ((unqualified a ≠ formal a c) ↔ a = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.TheCourtSettingOfTheAdmission
