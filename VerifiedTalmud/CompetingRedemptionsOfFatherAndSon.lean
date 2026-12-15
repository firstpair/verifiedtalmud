import VerifiedTalmud.Catalog
/-! 49b:6. Restrict the comparison to a father and son both awaiting redemption. Only priority is modeled. None denotes the preceding generation outside the two candidates. The father’s own redemption was originally his father’s responsibility. -/
namespace Talmud.CompetingRedemptionsOfFatherAndSon
open Catalog

def words : List String := ["הוא", "לפדות", "ובנו", "לפדות", "הוא", "קודם", "לבנו", "וכו':", "תנו", "רבנן", "הוא", "לפדות", "ובנו", "לפדות", "הוא", "קודם", "לבנו", "רבי", "יהודה", "אומר", "בנו", "קודמו", "שמצותו", "על", "אביו", "ומצות", "בנו", "עליו"]

inductive Recipient where | father | son deriving DecidableEq
abbrev first (yehuda : Bool) : Recipient := if yehuda then .son else .father
abbrev responsibility : Recipient → Option Recipient
  | .father => none
  | .son => some .father

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["הוא", "לפדות", "ובנו", "לפדות", "הוא", "קודם", "לבנו"] ∧
     (words.drop 17).take 5 = ["רבי", "יהודה", "אומר", "בנו", "קודמו"]) ∧
    (first false = .father ∧ first true = .son) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 6 = ["שמצותו", "על", "אביו", "ומצות", "בנו", "עליו"]) ∧
    (responsibility (first y) = some .father ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.CompetingRedemptionsOfFatherAndSon
