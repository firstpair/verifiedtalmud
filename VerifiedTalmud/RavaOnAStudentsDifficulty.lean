import VerifiedTalmud.Catalog
/-! 8a:4–5. In this reading the teacher’s unfriendly reception is the obstacle. The model orders the explanation before the response. Friends can intercede after the difficulty arises. Proper conduct from the start is presented separately as preferable. -/
namespace Talmud.RavaOnAStudentsDifficulty
open Catalog

def paragraph4 : List String := ["רבא", "אמר", "אם", "ראית", "תלמיד", "שלמודו", "קשה", "עליו", "כברזל", "בשביל", "רבו", "שאינו", "מסביר", "לו", "פנים", "שנאמר", "והוא", "לא", "פנים", "קלקל"]
def paragraph5 : List String := ["מאי", "תקנתיה", "ירבה", "עליו", "רעים", "שנאמר", "וחילים", "יגבר", "ויתרון", "הכשיר", "חכמה", "כ\"ש", "אם", "הוכשרו", "מעשיו", "בפני", "רבו", "מעיקרא"]

def words : List String := paragraph4 ++ paragraph5
abbrev stages := ["unfriendly reception","friends intercede"]
abbrev prevention := "good conduct from the outset"

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["בשביל", "רבו", "שאינו", "מסביר", "לו", "פנים"]) ∧
    (stages.head? = some "unfriendly reception") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 22).take 3 = ["ירבה", "עליו", "רעים"] ∧
     (words.drop 32).take 6 = ["אם", "הוכשרו", "מעשיו", "בפני", "רבו", "מעיקרא"]) ∧
    (stages.getLast? = some "friends intercede" ∧ prevention ∉ stages) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaOnAStudentsDifficulty
