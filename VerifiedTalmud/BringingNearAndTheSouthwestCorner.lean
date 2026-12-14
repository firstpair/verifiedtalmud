import VerifiedTalmud.Catalog
/-! 19b:8–10. The second verse only fixes the place; a verse that fixes a place (second flag) does not count as repetition. Rav Kahana and Rav Asi are left unnamed (several catalog entries each). “Before the Lord” and “in front of the altar” together give the southwest corner; both sides must hold. -/
namespace Talmud.BringingNearAndTheSouthwestCorner
open Catalog

def paragraph8 : List String := ["א\"ל", "רב", "כהנא", "ורב", "אסי", "לרב", "והרי", "הגשה", "דתנא", "בה", "קרא", "ולא", "מעכבא", "מאן", "תנא", "ביה", "דכתיב", "(ויקרא", "ז,", "א)", "זאת", "תורת", "המנחה", "הקרב", "אותה", "בני", "אהרן", "לפני", "ה'"]
def paragraph9 : List String := ["ההוא", "לקבוע", "לה", "מקום", "הוא", "דאתא", "דתניא", "לפני", "ה'", "יכול", "במערב", "ת\"ל", "אל", "פני", "המזבח"]
def paragraph10 : List String := ["אי", "אל", "פני", "המזבח", "יכול", "בדרום", "ת\"ל", "לפני", "ה'", "הא", "כיצד", "מגישה", "בקרן", "דרומית", "מערבית", "כנגד", "חודה", "של", "קרן", "ודיו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev indispensable (repeated placeFixing : Bool) := repeated && !placeFixing
abbrev cornerOK (south west : Bool) := south && west

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["לרב", "והרי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 7 = ["והרי", "הגשה", "דתנא", "בה", "קרא", "ולא", "מעכבא"]) ∧
    (indispensable r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 55).take 4 = ["מגישה", "בקרן", "דרומית", "מערבית"]) ∧
    (cornerOK true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BringingNearAndTheSouthwestCorner
