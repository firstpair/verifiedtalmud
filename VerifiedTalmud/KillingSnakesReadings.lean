import VerifiedTalmud.Catalog
/-! 121b:8–10. The flags stand for the approving and the disapproving reading. The question in the next paragraph treats them as alternatives. Assign each creature a degree of danger and suppose the snake or scorpion is at least as dangerous as the hornet. A threshold met by the hornet is then met by them. -/
namespace Talmud.KillingSnakesReadings
open Catalog

def paragraph8 : List String := ["א\"ר", "אבא", "בר", "כהנא", "פעם", "אחת", "נפל", "אחד", "בבהמ\"ד", "ועמד", "ניותי", "אחד", "והרגו", "אמר", "רבי", "פגע", "בו", "כיוצא", "בו"]
def paragraph9 : List String := ["איבעיא", "להו", "פגע", "בו", "כיוצא", "בו", "דשפיר", "עביד", "או", "לא", "ת\"ש", "דר'", "אבא", "בריה", "דר'", "חייא", "בר", "אבא", "ור'", "זירא", "הוו", "יתבי", "אקילעא", "דבי", "ר'", "ינאי", "נפק", "מילתא", "מבינייהו", "בעו", "מיניה", "מר'", "ינאי", "מהו", "להרוג", "נחשים", "ועקרבים", "בשבת", "אמר", "להו", "צירעה", "אני", "הורג", "נחש", "ועקרב", "לא", "כ\"ש", "דילמא", "לפי", "תומו", "דאמר", "רב", "יהודה", "רוק", "דורסו", "לפי", "תומו", "ואמר", "רב", "ששת", "נחש", "דורסו", "לפי", "תומו", "ואמר", "רב", "קטינא", "עקרב", "דורסו", "לפי", "תומו"]
def paragraph10 : List String := ["אבא", "בר", "מרתא", "דהוא", "אבא", "בר", "מניומי", "הוה", "מסקי", "ביה", "דבי", "ריש", "גלותא", "זוזי", "אייתיוהו", "קא", "מצערא", "ליה", "הוה", "שדי", "רוקא", "אמר", "להו", "ריש", "גלותא", "אייתו", "מאנא", "סחיפו", "עלויה", "אמר", "להו", "לא", "צריכתו", "הכי", "א\"ר", "יהודה", "רוק", "דורסו", "לפי", "תומו", "אמר", "להו", "צורבא", "מרבנן", "הוא", "שבקוהו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def kills (threshold danger : Nat) := threshold ≤ danger

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 1).take 3 = ["אבא", "בר", "כהנא"]) else
  if p = «rabi» then decide ((words.drop 13).take 3 = ["אמר", "רבי", "פגע"]) else
  if p = «rav-zera» then decide ((words.drop 38).take 1 = ["זירא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 44).take 1 = ["ינאי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 69).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rav-sheshet» then decide ((words.drop 78).take 1 = ["ששת"]) else
  if p = «rav-ketina» then decide ((words.drop 85).take 1 = ["קטינא"]) else
  if p = «abba-b-marta» then decide ((words.drop 90).take 3 = ["אבא", "בר", "מרתא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-ketina» = true ∧
     inPassage «abba-b-marta» = true ∧
     (words.drop 15).take 4 = ["פגע", "בו", "כיוצא", "בו"] ∧
     (words.drop 25).take 4 = ["דשפיר", "עביד", "או", "לא"]) ∧
    (a ≠ b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t w s : Nat) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-ketina» = true ∧
     inPassage «abba-b-marta» = true ∧
     (words.drop 59).take 6 = ["צירעה", "אני", "הורג", "נחש", "ועקרב", "לא"]) ∧
    (kills t w → w ≤ s → kills t s) := by
  refine ⟨by decide, ?_⟩
  unfold kills
  omega

end Talmud.KillingSnakesReadings
