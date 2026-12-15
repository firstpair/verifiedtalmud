import VerifiedTalmud.Catalog
/-! 45a:19. Separate Rav Yosef’s speech formula from the description of the master of the teaching. The description closes the folio. The identification on 45b is outside the citation. -/
namespace Talmud.WhoIntroducesTheMasterOfTheTeaching
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "מרא", "דשמעתא"]

abbrev speakerWords := (words.drop 1).take 2
abbrev subjectWords := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יוסף", "מרא", "דשמעתא"]) ∧
    (speakerWords = ["רב","יוסף"] ∧ subjectWords = ["מרא","דשמעתא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 2 = ["מרא", "דשמעתא"]) ∧
    (subjectWords.length = 2 ∧ subjectWords.drop 2 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoIntroducesTheMasterOfTheTeaching
