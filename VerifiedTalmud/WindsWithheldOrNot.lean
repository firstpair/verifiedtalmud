import VerifiedTalmud.Catalog
/-! 3b:6–8. Rav Yosef teaches that “He will close up the heavens” means from clouds and winds, so these can be withheld as a curse. The first flag marks a typical wind or cloud; the second the curse. The first speaks of a typical wind, never withheld; Rav Yosef’s of an atypical wind, which can be. A typical wind is not withheld even under the curse. -/
namespace Talmud.WindsWithheldOrNot
open Catalog

def paragraph6 : List String := ["ולא", "מיעצרי", "והתני", "רב", "יוסף", "(דברים", "יא,", "יז)", "ועצר", "את", "השמים", "מן", "העבים", "ומן", "הרוחות", "אתה", "אומר", "מן", "העבים", "ומן", "הרוחות", "או", "אינו", "אלא", "מן", "המטר", "כשהוא", "אומר", "ולא", "יהיה", "מטר", "הרי", "מטר", "אמור", "הא", "מה", "אני", "מקיים", "ועצר", "את", "השמים", "מן", "העבים", "ומן", "הרוחות"]
def paragraph7 : List String := ["קשיא", "רוחות", "ארוחות", "קשיא", "עבים", "אעבים", "עבים", "אעבים", "לא", "קשיא", "הא", "בחרפי", "הא", "באפלי"]
def paragraph8 : List String := ["רוחות", "ארוחות", "לא", "קשיא", "הא", "ברוח", "מצויה", "הא", "ברוח", "שאינה", "מצויה", "רוח", "שאינה", "מצויה", "חזיא", "לבי", "דרי", "אפשר", "בנפוותא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev withheld (typical curse : Bool) := curse && !typical

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 3 = ["והתני", "רב", "יוסף"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 7 = ["ועצר", "את", "השמים", "מן", "העבים", "ומן", "הרוחות"]) ∧
    (withheld t true = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 63).take 7 = ["הא", "ברוח", "מצויה", "הא", "ברוח", "שאינה", "מצויה"]) ∧
    (withheld true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WindsWithheldOrNot
