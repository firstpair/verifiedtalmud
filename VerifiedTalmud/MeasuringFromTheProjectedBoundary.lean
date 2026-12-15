import VerifiedTalmud.Catalog
/-! 55a:4–7. Use one outward axis in cubits. The projection changes the starting line and the allowance stays fixed. Compare the preserved dimensions with the rejected widening proposal. An already square town requires no change. -/
namespace Talmud.MeasuringFromTheProjectedBoundary
open Catalog

def paragraph4 : List String := ["תנו", "רבנן", "כיצד", "מעברין", "את", "הערים", "ארוכה", "כמות", "שהיא", "עגולה", "עושין", "לה", "זויות", "מרובעת", "אין", "עושין", "לה", "זויות", "היתה", "רחבה", "מצד", "אחד", "וקצרה", "מצד", "אחר", "רואין", "אותה", "כאילו", "היא", "שוה"]
def paragraph5 : List String := ["היה", "בית", "אחד", "יוצא", "כמין", "פגום", "או", "שני", "בתים", "יוצאין", "כמין", "שני", "פגומין", "רואין", "אותן", "כאילו", "חוט", "מתוח", "עליהן", "ומודד", "ממנו", "ולהלן", "אלפים", "אמה", "היתה", "עשויה", "כמין", "קשת", "או", "כמין", "גאם", "רואין", "אותה", "כאילו", "היא", "מלאה", "בתים", "וחצירות", "ומודד", "ממנו", "ולהלן", "אלפים", "אמה"]
def paragraph6 : List String := ["אמר", "מר", "ארוכה", "כמות", "שהיא", "פשיטא", "לא", "צריכא", "דאריכא", "וקטינא", "מהו", "דתימא", "ליתן", "לה", "פותיא", "אאורכה", "קמ\"ל"]
def paragraph7 : List String := ["מרובעת", "אין", "עושין", "לה", "זויות", "פשיטא", "לא", "צריכא", "דמרבעא", "ולא", "מרבעא", "בריבוע", "עולם", "מהו", "דתימא", "לירבעא", "בריבוע", "עולם", "קא", "משמע", "לן"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev limitAt (edge : Nat) := edge + 2000
abbrev rectangle (length width : Nat) := (length,width)

theorem textualCase (e d : Nat) :
    ((words.drop 43).take 11 = ["רואין", "אותן", "כאילו", "חוט", "מתוח", "עליהן", "ומודד", "ממנו", "ולהלן", "אלפים", "אמה"]) ∧
    (limitAt (e + d) = limitAt e + d) := by
  refine ⟨by decide, ?_⟩
  unfold limitAt; omega

theorem consequence (l w : Nat) :
    ((words.drop 75).take 4 = ["ארוכה", "כמות", "שהיא", "פשיטא"] ∧
     (words.drop 83).take 7 = ["מהו", "דתימא", "ליתן", "לה", "פותיא", "אאורכה", "קמ\"ל"]) ∧
    (rectangle l w = (l,l) ↔ w = l) := by
  refine ⟨by decide, ?_⟩
  simp [rectangle]

end Talmud.MeasuringFromTheProjectedBoundary
