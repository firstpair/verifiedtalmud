import VerifiedTalmud.Catalog
/-! 63b:1–2. Keep the verse interpretation distinct from the anonymous account. Track only the order reported. Compare positions in the narrative without making a general medical claim. -/
namespace Talmud.TheBarkBeforeTheOwnersReassurance
open Catalog

def paragraph1 : List String := ["מרעהו", "חסד", "שכן", "בלשון", "יונית", "קורין", "לכלב", "למס", "רב", "נחמן", "בר", "יצחק", "אמר", "אף", "פורק", "ממנו", "יראת", "שמים", "שנאמר", "(איוב", "ו,", "יד)", "ויראת", "שדי", "יעזוב"]
def paragraph2 : List String := ["ההיא", "איתתא", "דעיילא", "לההוא", "ביתא", "למיפא", "נבח", "בה", "כלבא", "איתעקר", "ולדה", "אמר", "לה", "מרי", "דביתא", "לא", "תידחלי", "דשקילי", "ניביה", "ושקילין", "טופריה", "אמרה", "ליה", "שקולא", "טיבותיך", "ושדיא", "אחיזרי", "כבר", "נד", "ולד"]

def words : List String := paragraph1 ++ paragraph2
abbrev commentator := «rav-nahman-b-yitzhak»
inductive Event where | bark | harm | reassurance | reply deriving DecidableEq
abbrev account := [Event.bark,.harm,.reassurance,.reply]

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 8).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 8).take 10 = ["רב", "נחמן", "בר", "יצחק", "אמר", "אף", "פורק", "ממנו", "יראת", "שמים"] ∧
     (words.drop 31).take 5 = ["נבח", "בה", "כלבא", "איתעקר", "ולדה"]) ∧
    (commentator = «rav-nahman-b-yitzhak» ∧ account.take 2 = [.bark,.harm]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 36).take 6 = ["אמר", "לה", "מרי", "דביתא", "לא", "תידחלי"] ∧
     (words.drop 52).take 3 = ["כבר", "נד", "ולד"]) ∧
    (account.idxOf .harm < account.idxOf .reassurance ∧ account.idxOf .reassurance < account.idxOf .reply) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBarkBeforeTheOwnersReassurance
