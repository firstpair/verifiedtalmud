import VerifiedTalmud.Catalog
/-! 146b:4–5. The first flag says the son turned out to be alive. The second says the giver’s assessed intent is followed, as Rabbi Shimon ben Menasya holds. Count the man led out in a collar, the one setting out to sea, the one leaving with a caravan and the dangerously ill. -/
namespace Talmud.AssessedIntentInGifts
open Catalog

def paragraph4 : List String := ["גמ׳", "מאן", "תנא", "דאזלינן", "בתר", "אומדנא", "אמר", "רב", "נחמן", "רבי", "שמעון", "בן", "מנסיא", "היא", "דתניא", "הרי", "שהלך", "בנו", "למדינת", "הים", "ושמע", "שמת", "בנו", "ועמד", "וכתב", "כל", "נכסיו", "לאחר", "ואחר", "כך", "בא", "בנו", "מתנתו", "מתנה", "רבי", "שמעון", "בן", "מנסיא", "אומר", "אין", "מתנתו", "מתנה", "(שאלמלא)", "היה", "יודע", "שבנו", "קיים", "לא", "היה", "כותבן"]
def paragraph5 : List String := ["רב", "ששת", "אמר", "ר'", "שמעון", "שזורי", "היא", "דתניא", "בראשונה", "היו", "אומרים", "היוצא", "בקולר", "ואמר", "כתבו", "גט", "לאשתי", "הרי", "אלו", "יכתבו", "ויתנו", "חזרו", "לומר", "אף", "המפרש", "והיוצא", "בשיירא", "רבי", "שמעון", "שזורי", "אומר", "אף", "המסוכן"]

def words : List String := paragraph4 ++ paragraph5
abbrev giftStands (sonAlive followIntent : Bool) := !(sonAlive && followIntent)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 9).take 4 = ["רבי", "שמעון", "בן", "מנסיא"]) else
  if p = «rav-sheshet» then decide ((words.drop 50).take 3 = ["רב", "ששת", "אמר"]) else
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 77).take 3 = ["רבי", "שמעון", "שזורי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 34).take 8 = ["רבי", "שמעון", "בן", "מנסיא", "אומר", "אין", "מתנתו", "מתנה"]) ∧
    (giftStands true f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 61).take 2 = ["היוצא", "בקולר"] ∧
     (words.drop 73).take 4 = ["אף", "המפרש", "והיוצא", "בשיירא"] ∧
     (words.drop 81).take 2 = ["אף", "המסוכן"]) ∧
    (a = 1 → b = 2 → c = 1 → a + b + c = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AssessedIntentInGifts
