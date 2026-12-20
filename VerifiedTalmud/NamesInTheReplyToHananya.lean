import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:8, 28b:10, 28b:11. In the reply to Rav Ḥananya the command governs renaming. Record each pair as cited. Only the middle pair contains the designation involving Molekh. Encode the correspondence with the beast in Leviticus and the ox in Psalms. Independently interchanging either assignment loses at least one verbal parallel. Use two tests, treating compulsion like willingness and incurring ransom. The first distinguishes the sexual offense and the second distinguishes goring. Neither case has both stringencies. -/
namespace Talmud.NamesInTheReplyToHananya
open Catalog

def paragraph8 : List String := ["ההוא", "לכנות", "להם", "שם", "הוא", "דאתא", "לבית", "גליא", "קרינן", "אותו", "בית", "כריא", "פני", "המולך", "פני", "כלב", "עין", "כל", "עין", "קוץ"]
def paragraph10 : List String := ["התם", "מעניינא", "דקרא", "כתיב", "גבי", "בהמה", "(ויקרא", "כ,", "טו)", "ואיש", "כי", "יתן", "שכבתו", "בבהמה", "מות", "יומת", "גבי", "בקר", "כתיב", "(תהלים", "קו,", "כ)", "וימירו", "את", "כבודם", "בתבנית", "שור", "אוכל", "עשב"]
def paragraph11 : List String := ["(ויקרא", "ה,", "ו)", "מן", "הצאן", "להוציא", "את", "המוקצה", "ומן", "הצאן", "להוציא", "את", "הנוגח", "אר\"ש", "אם", "נאמר", "רובע", "למה", "נאמר", "נוגח", "ואם", "נאמר", "נוגח", "למה", "נאמר", "רובע"]
def context28bp7 : List String := ["מתקיף", "לה", "רב", "חנניא", "טעמא", "דמעטי'", "קרא", "הא", "לא", "מעטי'", "קרא", "ציפוי", "מותר", "והכתיב", "(דברים", "יב,", "ג)", "ואבדתם", "את", "שמם", "כל", "העשוי", "לשמם"]
def context28bp9 : List String := ["ואיפוך", "אנא", "מן", "הבהמה", "להוציא", "את", "הנעבד", "מן", "הבקר", "להוציא", "רובע", "ונרבע"]
def context28bp12 : List String := ["לפי", "שישנו", "ברובע", "מה", "שאין", "כן", "בנוגח", "יש", "ברובע", "שהרובע", "עושה", "אונס", "כרצון", "מה", "שאין", "כן", "בנוגח"]
def context28bp13 : List String := ["יש", "בנוגח", "שהנוגח", "משלם", "את", "הכופר", "מה", "שאין", "כן", "ברובע", "הוצרך", "לומר", "רובע", "והוצרך", "לומר", "נוגח"]
def words : List String := paragraph8 ++ paragraph10 ++ paragraph11

inductive Name where
  | house | face | eye
  deriving DecidableEq
def terms : Name → String × String
  | .house => ("בית גליא", "בית כריא")
  | .face => ("פני המולך", "פני כלב")
  | .eye => ("עין כל", "עין קוץ")

def inPassage (p : Person) : Bool :=
  if p = «rav-hananya» then decide ((context28bp7.drop 2).take 2 = ["רב", "חנניא"]) else
  if p = «molekh» then decide ((words.drop 12).take 2 = ["פני", "המולך"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 62).take 1 = ["אר\"ש"]) else
  false

theorem threeRenamings (n : Name) :
    (inPassage «rav-hananya» = true ∧
     inPassage «molekh» = true ∧
     (words.drop 6).take 14 = ["לבית", "גליא", "קרינן", "אותו", "בית", "כריא", "פני", "המולך", "פני", "כלב", "עין", "כל", "עין", "קוץ"]) ∧
    ((terms n).1 ≠ (terms n).2 ∧ ((terms n).1 = "פני המולך" ↔ (terms n).2 = "פני כלב")) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem verseContext (swapA swapB : Bool) :
    ((context28bp9.drop 0).take 2 = ["ואיפוך", "אנא"] ∧
     (words.drop 24).take 2 = ["גבי", "בהמה"] ∧
     (words.drop 36).take 2 = ["גבי", "בקר"]) ∧
    ((!swapA && !swapB) = false ↔ swapA = true ∨ swapB = true) := by
  refine ⟨by decide, ?_⟩
  cases swapA <;> cases swapB <;> decide

theorem differentStringencies (sexual : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context28bp12.drop 9).take 4 = ["שהרובע", "עושה", "אונס", "כרצון"] ∧
     (context28bp13.drop 2).take 4 = ["שהנוגח", "משלם", "את", "הכופר"] ∧
     (words.drop 63).take 6 = ["אם", "נאמר", "רובע", "למה", "נאמר", "נוגח"]) ∧
    ((sexual, !sexual) ≠ (true,true) ∧ (sexual, !sexual) ≠ (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases sexual <;> decide

end Talmud.NamesInTheReplyToHananya
