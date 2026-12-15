import VerifiedTalmud.Catalog
/-! 88a:9. He criticizes speaking before listening and places hearing first in either case. The fragment breaks off as Rava begins replying. The interlocutor would condition acceptance on ability to fulfill the commands. This is his proposal alone. -/
namespace Talmud.RavaAndTheOrderOfHearing
open Catalog

def words : List String := ["ההוא", "צדוקי", "דחזייה", "לרבא", "דקא", "מעיין", "בשמעתא", "ויתבה", "אצבעתא", "דידיה", "תותי", "כרעא", "וקא", "מייץ", "בהו", "וקא", "מבען", "אצבעתיה", "דמא", "א\"ל", "עמא", "פזיזא", "דקדמיתו", "פומייכו", "לאודנייכו", "אכתי", "בפחזותייכו", "קיימיתו", "ברישא", "איבעי'", "לכו", "למשמע", "אי", "מציתו", "קבליתו", "ואי", "לא", "לא", "קבליתו", "א\"ל", "אנן"]

abbrev proposed (able : Bool) := if able then ["hear","accept"] else ["hear","decline"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 3 = ["דקדמיתו", "פומייכו", "לאודנייכו"] ∧
     (words.drop 28).take 4 = ["ברישא", "איבעי'", "לכו", "למשמע"]) ∧
    ((proposed a).head? = some "hear") := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 32).take 7 = ["אי", "מציתו", "קבליתו", "ואי", "לא", "לא", "קבליתו"]) ∧
    ((proposed a).getLast? = some "accept" ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavaAndTheOrderOfHearing
