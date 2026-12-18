import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 7a:8–9. He cites Hosea “Rejoice not, O Israel”; the first flag marks that the source is this verse, the second that the song is instrumental. From Hosea every song is forbidden. Without the verse from Hosea (first flag false), Isaiah would forbid only instrumental music (second flag) and vocal song would be permitted. -/
namespace Talmud.SongForbiddenAfterDestruction
open Catalog

def paragraph8 : List String := ["שלחו", "ליה", "למר", "עוקבא", "זמרא", "מנא", "לן", "דאסיר", "שרטט", "וכתב", "להו", "(הושע", "ט,", "א)", "אל", "תשמח", "ישראל", "אל", "גיל", "בעמים"]
def paragraph9 : List String := ["ולישלח", "להו", "מהכא", "(ישעיהו", "כד,", "ט)", "בשיר", "לא", "ישתו", "יין", "ימר", "שכר", "לשותיו", "אי", "מההוא", "ה\"א", "ה\"מ", "זמרא", "דמנא", "אבל", "דפומא", "שרי", "קמ\"ל"]

def words : List String := paragraph8 ++ paragraph9
abbrev songForbidden (fromHosea instrumental : Bool) := fromHosea || instrumental

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((words.drop 2).take 2 = ["למר", "עוקבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((paragraph8.drop 11).take 1 = ["(הושע"]) else
  if p = «isaiah» then decide ((paragraph9.drop 3).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (i : Bool) :
    (participant «hoshea-(the-prophet)» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «mar-ukva» = true ∧
     (words.drop 14).take 6 = ["אל", "תשמח", "ישראל", "אל", "גיל", "בעמים"]) ∧
    (songForbidden true i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (participant «hoshea-(the-prophet)» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «mar-ukva» = true ∧
     (words.drop 36).take 6 = ["ה\"מ", "זמרא", "דמנא", "אבל", "דפומא", "שרי"]) ∧
    (songForbidden false i = i)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SongForbiddenAfterDestruction
