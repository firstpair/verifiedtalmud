import VerifiedTalmud.Catalog
/-! 11a:3–5. In Ben Bag Bag’s response the first pair of cases is treated as anticipated and the second as public knowledge. Either premise blocks an unexpected hidden defect in the argument. Record possible annulment and Ulla’s concern about sharing teruma with the family. Acceptance removes the former concern. Transfer to agents or accompanying them removes the latter. The ordinary case has both concerns. -/
namespace Talmud.AcceptedDefectsAndTransferToAgents
open Catalog

def paragraph3 : List String := ["נמצא", "גנב", "או", "קוביוסטוס", "הגיעו", "מאי", "אמרת", "לסטים", "מזויין", "או", "נכתב", "למלכות", "הנהו", "קלא", "אית", "להו"]
def paragraph4 : List String := ["מכדי", "בין", "למר", "ובין", "למר", "לא", "אכלה", "מאי", "בינייהו"]
def paragraph5 : List String := ["איכא", "בינייהו", "קיבל", "מסר", "והלך:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
def context11ap2 : List String := ["ובן", "בג", "בג", "סימפון", "בעבדים", "לית", "ליה", "אי", "מומין", "שבגלוי", "הוא", "הא", "קא", "חזי", "ליה", "אי", "משום", "מומין", "שבסתר", "מאי", "נפקא", "ליה", "מיניה", "למלאכה", "קא", "בעי", "ליה", "לא", "איכפת", "ליה"]
def context11ap1 : List String := ["עד", "שתכנס", "לחופה", "משום", "דעולא"]
inductive Case where
  | home | accepted | delivered | accompanied
  deriving DecidableEq
def concerns (c : Case) := (c != .accepted, c == .home || c == .accepted)
def hiddenAndUnexpected (known expected : Bool) := !known && !expected
def inPassage (p : Person) : Bool :=
  if p = «yochanan-ben-bag-bag» then decide ((context11ap2.drop 0).take 3 = ["ובן", "בג", "בג"]) else
  if p = «ulla» then decide ((context11ap1.drop 4).take 1 = ["דעולא"]) else
  false

theorem textualCase (known expected : Bool) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 0).take 5 = ["נמצא", "גנב", "או", "קוביוסטוס", "הגיעו"] ∧
     (words.drop 7).take 9 = ["לסטים", "מזויין", "או", "נכתב", "למלכות", "הנהו", "קלא", "אית", "להו"]) ∧
    (hiddenAndUnexpected known true = false ∧ hiddenAndUnexpected true expected = false) := by
  refine ⟨by decide, ?_⟩
  cases known <;> cases expected <;> decide

theorem consequence (c : Case) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 17).take 8 = ["בין", "למר", "ובין", "למר", "לא", "אכלה", "מאי", "בינייהו"] ∧
     (words.drop 27).take 3 = ["קיבל", "מסר", "והלך:"]) ∧
    (((concerns c).1 ≠ (concerns c).2 ↔ c ≠ .home) ∧ concerns .accepted = (false,true) ∧ concerns .delivered = concerns .accompanied) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AcceptedDefectsAndTransferToAgents
