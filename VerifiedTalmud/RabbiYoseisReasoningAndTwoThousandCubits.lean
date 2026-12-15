import VerifiedTalmud.Catalog
/-! 51a:5–7. The first flag says the listener accepts the ruling on its own reasoning, the second that it is attributed to Rabbi Yosei. Rabbi Yosei’s reasons are with him, so a ruling given in his name is accepted. The numbers stand for the verse’s two phrases: 0 “remain in his place”, four cubits; 1 “let no man go out of his place”, two thousand cubits. -/
namespace Talmud.RabbiYoseisReasoningAndTwoThousandCubits
open Catalog

def paragraph5 : List String := ["ולא", "היא", "לא", "תנא", "ליה", "כר'", "יוסי", "אלא", "כי", "היכי", "דליקבל", "לה", "מיניה", "משום", "דר'", "יוסי", "נימוקו", "עמו:"]
def paragraph6 : List String := ["אם", "אינו", "מכיר", "או", "שאינו", "בקי", "וכו':"]
def paragraph7 : List String := ["הני", "אלפים", "אמה", "היכן", "כתיבן", "דתניא", "(שמות", "טז,", "כט)", "שבו", "איש", "תחתיו", "אלו", "ארבע", "אמות", "אל", "יצא", "איש", "ממקומו", "אלו", "אלפים", "אמה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev accepted (reasoned citedAsYosei : Bool) : Bool := reasoned || citedAsYosei
abbrev limit (place : Nat) : Nat := if place == 0 then 4 else 2000

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 2 = ["דר'", "יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 4 = ["משום", "דר'", "יוסי", "נימוקו"]) ∧
    (accepted false c = c ∧ accepted true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 34).take 13 = ["שבו", "איש", "תחתיו", "אלו", "ארבע", "אמות", "אל", "יצא", "איש", "ממקומו", "אלו", "אלפים", "אמה"]) ∧
    (limit 0 = 4 ∧ limit 1 = 2000 ∧ limit 1 = 500 * limit 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiYoseisReasoningAndTwoThousandCubits
