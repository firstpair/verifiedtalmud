import VerifiedTalmud.Catalog
/-! 17a:24–26. The first flag marks the ban laid on an unknown culprit, the second that the dog ate the shoes. Fire caught its tail, as Rav Yosef said a ban works even on a dog’s tail. The first flag marks the written ban, the second that he put it in a jug. -/
namespace Talmud.BanOnTheDogAndTheBanInAJug
open Catalog

def paragraph24 : List String := ["אמר", "רב", "יוסף", "שדי", "שמתא", "אגנובתא", "דכלבא", "ואיהי", "דידה", "עבדה", "דההוא", "כלבא", "דהוה", "אכיל", "מסאני", "דרבנן", "ולא", "הוו", "קא", "ידעי", "מנו", "ושמתו", "ליה", "איתלי", "ביה", "נורא", "בגנובתיה", "ואכלתיה"]
def paragraph25 : List String := ["ההוא", "אלמא", "דהוה", "קא", "מצער", "ליה", "לההוא", "צורבא", "מרבנן", "אתא", "לקמיה", "דרב", "יוסף", "א\"ל", "זיל", "שמתיה", "א\"ל", "מסתפינא", "מיניה"]
def paragraph26 : List String := ["אמר", "ליה", "שקילי", "פתיחא", "עליה", "כל", "שכן", "דמסתפינא", "מיניה", "א\"ל", "שקליה", "אחתיה", "בכדא"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
abbrev dogPunished (bannedUnknown ateShoes : Bool) := bannedUnknown && ateShoes
abbrev hiddenBan (written putInJug : Bool) := written && putInJug

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "שדי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 23).take 5 = ["איתלי", "ביה", "נורא", "בגנובתיה", "ואכלתיה"]) ∧
    (dogPunished true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (j : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 57).take 3 = ["שקליה", "אחתיה", "בכדא"]) ∧
    (hiddenBan true j = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.BanOnTheDogAndTheBanInAJug
