import VerifiedTalmud.Catalog
/-! 82b:16–17. Rav Yosef taught the curse “may the sorcerer strike his sorcerer”, which sounds like blessing the Name; so the case belongs with cursing God, though no court punishes it. The first flag is a punishment by the court; the second that the curse is a euphemism for cursing the Name. Rav Kahana had forgotten it, was taught it in a dream, and Rav reminded him of his learning. The first flag is that he was taught it; the second that he was reminded. Rav Kahana is left unnamed until the catalog separates the Sages of that name. -/
namespace Talmud.CurseThatSoundsLikeABlessing
open Catalog

def paragraph16 : List String := ["והא", "המקלל", "את", "הקוסם", "הא", "תני", "רב", "יוסף", "יכה", "קוסם", "את", "קוסמו", "דמיחזי", "כמברך", "את", "השם"]
def paragraph17 : List String := ["והא", "בועל", "את", "הכותית", "הא", "אקריוה", "לרב", "כהנא", "בחלמיה", "ואדכריה", "רב", "לגמריה"]

def words : List String := paragraph16 ++ paragraph17
abbrev strikeable (torahPunished euphemism : Bool) : Bool := torahPunished || euphemism
abbrev remembered (taught reminded : Bool) : Bool := taught || reminded

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["רב", "יוסף"]) else
  if p = «rav» then decide ((words.drop 6).take 1 = ["רב"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 4 = ["יכה", "קוסם", "את", "קוסמו"]) ∧
    (strikeable t true = true ∧ strikeable false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 3 = ["ואדכריה", "רב", "לגמריה"]) ∧
    (remembered false true = true ∧ remembered t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CurseThatSoundsLikeABlessing
