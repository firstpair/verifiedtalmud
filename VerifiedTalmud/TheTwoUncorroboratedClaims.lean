import VerifiedTalmud.Catalog
/-! 2b:22–23. Assume a positive assertion. In the first version only the claimed warning is tested for corroboration here. Compare the two versions after exchanging the roles of warning and seclusion. This isolates the objection without adjudicating the report. -/
namespace Talmud.TheTwoUncorroboratedClaims
open Catalog

def paragraph22 : List String := ["השיבו", "חכמים", "לדברי", "ר'", "יוסי", "בר'", "יהודה", "אין", "לדבר", "סוף", "מאי", "ניהו", "דזמנין", "דלא", "קני", "ואמר", "קנאי"]
def paragraph23 : List String := ["הא", "למשנתינו", "יש", "לדבר", "סוף", "זמנין", "דלא", "איסתתר", "ואמר", "איסתתר"]

def words : List String := paragraph22 ++ paragraph23
abbrev unsupported (claim event : Bool) := claim && !event
abbrev risk (warningAlone warned secluded : Bool) := if warningAlone then unsupported true warned else unsupported true secluded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 3).take 4 = ["ר'", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 10 = ["השיבו", "חכמים", "לדברי", "ר'", "יוסי", "בר'", "יהודה", "אין", "לדבר", "סוף"] ∧
     (words.drop 12).take 5 = ["דזמנין", "דלא", "קני", "ואמר", "קנאי"]) ∧
    (risk true w s = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 17).take 10 = ["הא", "למשנתינו", "יש", "לדבר", "סוף", "זמנין", "דלא", "איסתתר", "ואמר", "איסתתר"]) ∧
    (risk false w s = risk true s w ∧ risk false w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.TheTwoUncorroboratedClaims
