import VerifiedTalmud.Catalog
/-! 87b:14–15. The flags mark that scales are proper and that equal parts are needed. Since scales are not brought in, the parts are divided by hand. The flags mark that weighing bread is written in the curse and that this is in the Temple. Weighing bread appears in the curse (Leviticus 26:26), so it is not proper. -/
namespace Talmud.NoScalesForTheGriddleCakes
open Catalog

def paragraph14 : List String := ["בעא", "מיניה", "רמי", "בר", "חמא", "מרב", "חסדא", "חביתי", "כהן", "גדול", "במה", "מחלקן", "לחלות", "ביד", "או", "בכלי", "פשיטא", "דביד", "דאי", "בכלי", "טורטני", "יכניס"]
def paragraph15 : List String := ["ויכניס", "כיון", "דבקללה", "כתיב", "לאו", "אורח", "ארעא"]

def words : List String := paragraph14 ++ paragraph15
abbrev byHand (scalesProper equalParts : Bool) : Bool := !scalesProper && equalParts
abbrev properToWeigh (inCurse inTemple : Bool) : Bool := !inCurse && inTemple

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((words.drop 6).take 1 = ["חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 16).take 2 = ["פשיטא", "דביד"]) ∧
    (byHand false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 23).take 6 = ["כיון", "דבקללה", "כתיב", "לאו", "אורח", "ארעא"]) ∧
    (properToWeigh true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NoScalesForTheGriddleCakes
