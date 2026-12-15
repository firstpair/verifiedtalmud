import VerifiedTalmud.Catalog
/-! 39b:6–7. The first flag says the ruling follows Rabban Shimon ben Gamliel, the second that the later act showed the intent. Out of respect for him, whose view is that the end proves the beginning, they did not state a permission. The first flag says the husband was healthy, the second that he later gave the document. A healthy man who said “write a bill of divorce” may have been joking; it takes effect only through a later act. The Rabban Shimon ben Gamliel of the Mishnah is taken to be the second. -/
namespace Talmud.EndRevealsBeginningForRabbanShimon
open Catalog

def paragraph6 : List String := ["אלא", "אמר", "רב", "שיזבי", "לא", "אמרו", "בה", "היתר", "משום", "כבודו", "דרשב\"ג", "הי", "רשב\"ג"]
def paragraph7 : List String := ["אילימא", "רשב\"ג", "דגיטין", "דתנן", "הבריא", "שאמר", "כתבו", "גט", "לאשתי", "רצה", "לשחק", "בה"]

def words : List String := paragraph6 ++ paragraph7
abbrev endProvesStart (followsRsg laterAct : Bool) : Bool := followsRsg && laterAct
abbrev effective (healthy laterGives : Bool) : Bool := !healthy || laterGives

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((words.drop 2).take 2 = ["רב", "שיזבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 2 = ["הי", "רשב\"ג"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 4).take 6 = ["לא", "אמרו", "בה", "היתר", "משום", "כבודו"]) ∧
    (endProvesStart true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 17).take 8 = ["הבריא", "שאמר", "כתבו", "גט", "לאשתי", "רצה", "לשחק", "בה"]) ∧
    (effective true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.EndRevealsBeginningForRabbanShimon
