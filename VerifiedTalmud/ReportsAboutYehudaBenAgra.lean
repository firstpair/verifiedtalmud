import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 53a:19. Keep the patronymic in the first attribution when distinguishing the two Yehudas. The final attribution uses the short tannaitic name. The timing comparison continues beyond the quoted fragment. -/
namespace Talmud.ReportsAboutYehudaBenAgra
open Catalog

def words : List String := ["תרי", "תנאי", "ואליבא", "דרבי", "יהודה", "בן", "אגרא", "האי", "תנא", "סבר", "שלים", "בין", "השמשות", "דר'", "יהודה"]

abbrev attributedTeacher := (words.drop 3).take 4
abbrev twilightTeacher := words.drop 13

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-agra» then decide ((words.drop 3).take 4 = ["דרבי", "יהודה", "בן", "אגרא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["דר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-agra» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["תרי", "תנאי", "ואליבא", "דרבי", "יהודה", "בן", "אגרא"]) ∧
    (attributedTeacher = ["דרבי","יהודה","בן","אגרא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-agra» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 8 = ["האי", "תנא", "סבר", "שלים", "בין", "השמשות", "דר'", "יהודה"]) ∧
    (twilightTeacher = ["דר'","יהודה"] ∧ twilightTeacher ≠ attributedTeacher) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReportsAboutYehudaBenAgra
