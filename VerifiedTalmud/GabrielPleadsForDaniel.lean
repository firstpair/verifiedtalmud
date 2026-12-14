import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77a:7–8. The flags mark pleading for Israel and citing “I have come because of your words” (Daniel 10:12). Gabriel does both and is admitted. The flags mark a sealed decree and its being swallowed. On both versions the swallowed letter was erased. Dubiel, the angel of Persia, has no catalog entry. -/
namespace Talmud.GabrielPleadsForDaniel
open Catalog

def paragraph7 : List String := ["אמר", "לפניו", "רבש\"ע", "אם", "יהיו", "כל", "חכמי", "או\"ה", "בכף", "מאזנים", "ודניאל", "איש", "חמודות", "בכף", "שניה", "לא", "נמצא", "מכריע", "את", "כולם", "אמר", "הקב\"ה", "מי", "הוא", "זה", "שמלמד", "זכות", "על", "בני", "אמרו", "לפניו", "רבש\"ע", "גבריאל", "אמר", "להם", "יבא", "שנאמר", "(דניאל", "י,", "יב)", "ואני", "באתי", "בדבריך", "אמר", "להו", "ליעול", "אעיילוהו"]
def paragraph8 : List String := ["אתא", "אשכחיה", "לדוביאל", "דנקט", "ליה", "לאיגרתיה", "בידיה", "בעא", "למרמא", "מיניה", "בלעה", "איכא", "דאמרי", "מיכתב", "הוה", "כתיבא", "מיחתם", "לא", "הוי", "חתמא", "איכא", "דאמרי", "אף", "מיחתם", "נמי", "הוה", "חתמא", "כדבלעיה", "מחיק", "לה", "מיניה", "היינו", "דבמלכותא", "דפרס", "איכא", "דיהיב", "כרגא", "ואיכא", "דלא", "יהיב", "כרגא", "(דניאל", "י,", "כ)", "ואני", "יוצא", "והנה", "שר", "יון", "בא", "עוי", "עוי", "וליכא", "דאשגח", "ביה"]

def words : List String := paragraph7 ++ paragraph8
abbrev admitted (pleads citesVerse : Bool) : Bool := pleads && citesVerse
abbrev decreeErased (sealed swallowed : Bool) : Bool := swallowed

def inPassage (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 10).take 3 = ["ודניאל", "איש", "חמודות"]) else
  if p = «gabriel» then decide ((words.drop 32).take 1 = ["גבריאל"]) else
  false

theorem textualCase (p c : Bool) :
    (inPassage «daniel» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 22).take 7 = ["מי", "הוא", "זה", "שמלמד", "זכות", "על", "בני"]) ∧
    (admitted p c = true ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «daniel» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 67).take 7 = ["איכא", "דאמרי", "אף", "מיחתם", "נמי", "הוה", "חתמא"]) ∧
    (decreeErased s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GabrielPleadsForDaniel
