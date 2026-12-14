import VerifiedTalmud.Catalog
/-! 57b:5–7. The flags record an objection by the girl and by her father. Either can prevent it. Let d be the period Rav Huna allows and k the days elapsed. -/
namespace Talmud.MinorBrideObjections
open Catalog

def paragraph5 : List String := ["אמר", "רבי", "זירא", "תנא", "קטנה", "בין", "היא", "ובין", "אביה", "יכולין", "לעכב", "בשלמא", "איהי", "מצי", "מעכבא", "אלא", "אביה", "אי", "איהי", "ניחא", "לה", "אביה", "מאי", "נפקא", "ליה", "מינה", "סבר", "השתא", "לא", "ידעה", "למחר", "מימרדא", "ונפקא", "ואתיא", "ונפלה", "עילואי"]
def paragraph6 : List String := ["אמר", "רבי", "אבא", "בר", "לוי", "אין", "פוסקין", "על", "הקטנה", "להשיאה", "כשהיא", "קטנה", "אבל", "פוסקין", "על", "הקטנה", "להשיאה", "כשהיא", "גדולה", "פשיטא", "מהו", "דתימא", "ליחוש", "דלמא", "מעיילא", "פחדא", "מהשתא", "וחלשה", "קא", "משמע", "לן"]
def paragraph7 : List String := ["אמר", "רב", "הונא", "בגרה", "יום", "אחד", "ונתקדשה", "נותנין", "לה", "שלשים", "יום", "כאלמנה", "מיתיבי", "בגרה", "הרי", "היא", "כתבועה", "מאי", "לאו", "כתבועה", "דבתולה", "לא", "כתבועה", "דאלמנה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev proceeds (sheObjects fatherObjects : Bool) := !sheObjects && !fatherObjects

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "זירא"]) else
  if p = «rav-huna» then decide ((words.drop 67).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 4).take 7 = ["קטנה", "בין", "היא", "ובין", "אביה", "יכולין", "לעכב"]) ∧
    (proceeds s f = true ↔ s = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (d k : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 74).take 5 = ["נותנין", "לה", "שלשים", "יום", "כאלמנה"]) ∧
    (d = 30 → k ≤ d → (d - k) + k = 30) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MinorBrideObjections
