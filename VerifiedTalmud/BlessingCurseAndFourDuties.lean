import VerifiedTalmud.Catalog
/-! 37a:11. Compare the two ordered scope pairs in the baraita. Count learning, teaching, guarding and doing separately under each of the four formulas, before any repetition at other sites. -/
namespace Talmud.BlessingCurseAndFourDuties
open Catalog

def words : List String := ["הפכו", "פניהם", "כלפי", "הר", "גריזים", "ופתחו", "בברכה", "כו'", "תנו", "רבנן", "ברוך", "בכלל", "ברוך", "בפרט", "ארור", "בכלל", "ארור", "בפרט", "ללמוד", "וללמד", "לשמור", "ולעשות", "הרי"]

abbrev forms66 := words.count "ברוך" + words.count "ארור"
abbrev duties66 := (words.drop (words.idxOf "ללמוד")).take 4

theorem textualCase  :
    ((words.drop 10).take 8 = ["ברוך", "בכלל", "ברוך", "בפרט", "ארור", "בכלל", "ארור", "בפרט"]) ∧
    ((words.drop (words.idxOf "ברוך")).take 4 = ["ברוך","בכלל","ברוך","בפרט"] ∧ (words.drop (words.idxOf "ארור")).take 4 = ["ארור","בכלל","ארור","בפרט"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["ללמוד", "וללמד", "לשמור", "ולעשות"]) ∧
    (duties66 = ["ללמוד","וללמד","לשמור","ולעשות"] ∧ forms66 * duties66.length = 16) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingCurseAndFourDuties
