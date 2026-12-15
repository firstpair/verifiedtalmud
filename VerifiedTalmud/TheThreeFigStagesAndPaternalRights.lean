import VerifiedTalmud.Catalog
/-! 47a:9–10. The coordinates record finds, earnings and annulment of vows in the mishna’s classification. Restrict the comparison to the three stages and enumerated rights. -/
namespace Talmud.TheThreeFigStagesAndPaternalRights
open Catalog

def paragraph9 : List String := ["מתני׳", "משל", "משלו", "חכמים", "באשה", "פגה", "בוחל", "וצמל", "פגה", "עודה", "תנוקת", "בוחל", "אלו", "ימי", "נעוריה"]
def paragraph10 : List String := ["בזו", "ובזו", "אמרו", "אביה", "זכאי", "במציאתה", "ובמעשה", "ידיה", "ובהפרת", "נדריה", "צמל", "כיון", "שבגרה", "שוב", "אין", "לאביה", "רשות", "בה"]

def words : List String := paragraph9 ++ paragraph10
inductive Stage62 where | paga | bohal | tzemel deriving DecidableEq
open Stage62
abbrev rights62 (s : Stage62) := let active := decide (s ≠ tzemel); (active,active,active)

theorem textualCase  :
    ((words.drop 8).take 7 = ["פגה", "עודה", "תנוקת", "בוחל", "אלו", "ימי", "נעוריה"] ∧
     (words.drop 18).take 7 = ["אביה", "זכאי", "במציאתה", "ובמעשה", "ידיה", "ובהפרת", "נדריה"]) ∧
    (paga ≠ bohal ∧ rights62 paga = rights62 bohal ∧ rights62 paga = (true,true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Stage62) :
    ((words.drop 25).take 8 = ["צמל", "כיון", "שבגרה", "שוב", "אין", "לאביה", "רשות", "בה"]) ∧
    (rights62 s = (false,false,false) ↔ s = tzemel) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheThreeFigStagesAndPaternalRights
