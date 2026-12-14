import VerifiedTalmud.Catalog
/-! 45a:5–6. The flag marks the party holding the produce. The flags record that the money changer received the dinar and that he handed over coins. -/
namespace Talmud.ShopkeeperProduceInHand
open Catalog

def paragraph5 : List String := ["אמר", "לחנוני", "תן", "לי", "בדינר", "פירות", "ונתן", "לו", "אמר", "לו", "תן", "לי", "אותו", "דינר", "אמר", "לו", "נתתיו", "לך", "ונתתו", "באונפלי", "ישבע", "בעל", "הבית", "שנתן", "לו", "את", "הדינר", "אמר", "לו", "תן", "לי", "את", "הפירות", "אמר", "לו", "נתתים", "לך", "והולכתים", "לתוך", "ביתך", "ישבע", "חנוני", "רבי", "יהודה", "אומר", "כל", "שהפירות", "בידו", "ידו", "על", "העליונה"]
def paragraph6 : List String := ["אמר", "לשולחני", "תן", "לי", "בדינר", "מעות", "ונתן", "לו", "אמר", "לו", "תן", "לי", "את", "הדינר", "אמר", "לו", "נתתי", "לך", "ונתתו", "באונפלי", "ישבע", "בעל", "הבית", "נתן", "לו", "את", "הדינר", "אמר", "לו", "תן", "לי", "את", "המעות", "אמר", "לו", "נתתים", "לך", "והשלכת", "לתוך", "כיסך", "ישבע", "שולחני", "רבי", "יהודה", "אומר", "אין", "דרך", "שולחני", "ליתן", "איסר", "עד", "שיטול", "דינר"]

def words : List String := paragraph5 ++ paragraph6
abbrev upperHand (holdsProduce : Bool) := holdsProduce
abbrev consistent (received gaveCoins : Bool) := !gaveCoins || received

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 43).take 1 = ["יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 6 = ["כל", "שהפירות", "בידו", "ידו", "על", "העליונה"]) ∧
    (upperHand h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 96).take 8 = ["אין", "דרך", "שולחני", "ליתן", "איסר", "עד", "שיטול", "דינר"]) ∧
    (consistent r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShopkeeperProduceInHand
