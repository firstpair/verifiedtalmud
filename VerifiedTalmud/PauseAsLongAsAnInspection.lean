import VerifiedTalmud.Catalog
/-! 32a:4. A pause as long as a slaughter; the flags mark pauses of that length and of an inspection’s length, and Rabbi Shimon’s view. Only a pause as long as an inspection disqualifies. Rabbi Shimon in this mishna is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.PauseAsLongAsAnInspection
open Catalog

def words : List String := ["מתני׳", "נפלה", "סכין", "והגביהה", "נפלו", "כליו", "והגביהן", "השחיז", "את", "הסכין", "ועף", "בא", "חבירו", "ושחט", "אם", "שהה", "כדי", "שחיטה", "פסולה", "רבי", "שמעון", "אומר", "אם", "שהה", "כדי", "ביקור:"]

abbrev invalid (pausedSlaughterTime pausedInspectionTime shimonView : Bool) : Bool := if shimonView then pausedInspectionTime else pausedSlaughterTime

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 5 = ["אם", "שהה", "כדי", "שחיטה", "פסולה"]) ∧
    (invalid true i false = true ∧ invalid false i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 4 = ["אם", "שהה", "כדי", "ביקור:"]) ∧
    (invalid s true true = true ∧ invalid s false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PauseAsLongAsAnInspection
