import VerifiedTalmud.Catalog
/-! 45a:1–2. The first flag marks that the father betrothed her, the second that the earlier money was only a sale with designation, not betrothal money. A father cannot sell his daughter after a marriage he arranged; a daughter never so betrothed may be sold. She was widowed from a designation, and on the view of Rabbi Yosei son of Rabbi Yehuda the original money was not given for betrothal; so the sale remains possible whoever arranged it. Rabbi Yitzḥak is the Amora. -/
namespace Talmud.WidowSoldAfterDesignation
open Catalog

def paragraph1 : List String := ["ושוין", "שמוכרה", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "האי", "אלמנה", "היכי", "דמי", "אילימא", "דקדשה", "אביה", "מי", "מצי", "מזבין", "לה", "הא", "אין", "אדם", "מוכר", "את", "בתו", "לשפחות", "אחר", "אישות", "אלא", "לאו", "דקדיש", "איהי", "נפשה", "וקא", "קרי", "לה", "אלמנה"]
def paragraph2 : List String := ["אמר", "רב", "עמרם", "אמר", "ר'", "יצחק", "הכא", "בקידושי", "יעוד", "ואליבא", "דר'", "יוסי", "בר'", "יהודה", "דאמר", "מעות", "הראשונות", "לאו", "לקידושין", "ניתנו"]

def words : List String := paragraph1 ++ paragraph2
abbrev canSellAsMaid (fatherBetrothed designationOnly : Bool) : Bool := !fatherBetrothed || designationOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 38).take 3 = ["אמר", "רב", "עמרם"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 41).take 3 = ["אמר", "ר'", "יצחק"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 48).take 4 = ["דר'", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 20).take 9 = ["הא", "אין", "אדם", "מוכר", "את", "בתו", "לשפחות", "אחר", "אישות"]) ∧
    (canSellAsMaid true false = false ∧ canSellAsMaid false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 53).take 5 = ["מעות", "הראשונות", "לאו", "לקידושין", "ניתנו"]) ∧
    (canSellAsMaid b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WidowSoldAfterDesignation
