import VerifiedTalmud.Catalog
/-! 36b:9–11. The flags mark following a minority view and citing a verse for it. He cited “as written in the book of the Torah of Moses”, which justifies the minority order. The flags mark the verbal analogy of “atonement” and the goat’s atonement being by words. With both, the bull’s atonement is also by words of confession. -/
namespace Talmud.ConfessingLikeRabbiMeir
open Catalog

def paragraph9 : List String := ["ההוא", "דנחית", "קמיה", "דרבה", "ועבד", "כר\"מ", "א\"ל", "שבקת", "רבנן", "ועבדת", "כר\"מ", "א\"ל", "כר\"מ", "סבירא", "לי", "כדכתיב", "בספר", "אורייתא", "דמשה"]
def paragraph10 : List String := ["ת\"ר", "וכפר", "בכפרת", "דברים", "הכתוב", "מדבר", "אתה", "אומר", "בכפרת", "דברים", "או", "אינו", "אלא", "כפרת", "דמים"]
def paragraph11 : List String := ["הרי", "אני", "דן", "נאמרה", "כאן", "כפרה", "ונאמרה", "להלן", "כפרה", "מה", "כפרה", "האמורה", "בשעיר", "דברים", "אף", "כפרה", "האמורה", "בפר", "דברים"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev justified (minority citesVerse : Bool) : Bool := !minority || citesVerse
abbrev wordsAtone (analogy goatWords : Bool) : Bool := analogy && goatWords

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 2 = ["דרבה", "ועבד"]) else
  if p = «moses» then decide ((words.drop 18).take 1 = ["דמשה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «moses» = true ∧
     (words.drop 7).take 3 = ["שבקת", "רבנן", "ועבדת"]) ∧
    (justified true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a g : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «moses» = true ∧
     (words.drop 43).take 10 = ["מה", "כפרה", "האמורה", "בשעיר", "דברים", "אף", "כפרה", "האמורה", "בפר", "דברים"]) ∧
    (wordsAtone a g = true ↔ a = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases g <;> decide

end Talmud.ConfessingLikeRabbiMeir
