import VerifiedTalmud.Catalog
/-! 73a:11. The flag marks a piece cut from the fetus rather than from the mother’s own organs. A piece cut from the fetus before slaughter is permitted once the mother is slaughtered. Rabbi Meir, the speaker supplied by the English, is not in the Hebrew of this paragraph and is left unnamed. They are forbidden, so slaughter shields what is not its body more than its own body. -/
namespace Talmud.SlaughterShieldsWhatIsNotItsBody
open Catalog

def words : List String := ["אמר", "להן", "לא", "אם", "טיהרה", "שחיטת", "טרפה", "אותה", "דבר", "שהיא", "גופה", "תטהר", "את", "האבר", "דבר", "שאינו", "גופה", "אמרו", "לו", "הרבה", "מצלת", "על", "שאינו", "גופה", "יותר", "מגופה", "שהרי", "שנינו", "חותך", "מן", "העובר", "שבמעיה", "מותר", "באכילה", "מן", "הטחול", "ומן", "הכליות", "אסור", "באכילה"]

abbrev permittedPiece (fetus : Bool) : Bool := fetus

theorem textualCase  :
    ((words.drop 28).take 6 = ["חותך", "מן", "העובר", "שבמעיה", "מותר", "באכילה"]) ∧
    (permittedPiece true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 6 = ["מן", "הטחול", "ומן", "הכליות", "אסור", "באכילה"]) ∧
    (permittedPiece false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterShieldsWhatIsNotItsBody
