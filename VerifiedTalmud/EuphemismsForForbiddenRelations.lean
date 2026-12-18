import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 25a:14–15. Rendering 1 is reading “the nakedness of your father” as his shame; 0 is the plain reading. Rav Yosef teaches that such a reader is silenced. Rendering 2 turns the verse into a ban on fathering a child with a gentile woman, one raised for idol worship; the mishna silences one who translates it so in public. -/
namespace Talmud.EuphemismsForForbiddenRelations
open Catalog

def paragraph14 : List String := ["המכנה", "בעריות", "משתקין", "אותו:", "תנא", "רב", "יוסף", "קלון", "אביו", "וקלון", "אמו:"]
def paragraph15 : List String := ["האומר", "ומזרעך", "לא", "תתן", "להעביר", "וכו':", "תנא", "דבי", "רבי", "ישמעאל", "בישראל", "הבא", "על", "הכותית", "והוליד", "ממנה", "בן", "לע\"ז", "הכתוב", "מדבר:"]

def words : List String := paragraph14 ++ paragraph15
abbrev silenced (rendering : Nat) : Bool := rendering == 1 || rendering == 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 1 = ["יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((paragraph15.drop 8).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 6 = ["תנא", "רב", "יוסף", "קלון", "אביו", "וקלון"]) ∧
    (silenced 1 = true ∧ silenced 0 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 21).take 4 = ["בישראל", "הבא", "על", "הכותית"]) ∧
    (silenced 2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EuphemismsForForbiddenRelations
