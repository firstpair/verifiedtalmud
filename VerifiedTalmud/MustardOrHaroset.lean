import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41a:1. Rav Nahman bar Yitzhak asks Rav Huna son of Rav Yehuda at 40b:17–41a:1. Each function returns whether flour must be burned immediately. Rav Kahana at 41a:2 limits Rabbi Meir’s dispute with the Rabbis to mustard. The uniform reading applies the dispute to both. Under either reading Rabbi Meir requires immediate burning in mustard and the Rabbis do not. -/
namespace Talmud.MustardOrHaroset
open Catalog

def words : List String := ["אחרוסת", "קאמר", "מר", "או", "אחרדל", "קאמר", "מר", "א\"ל", "למאי", "נפקא", "מינה"]

def context40bp17 : List String := ["ותניא", "נמי", "הכי", "אין", "נותנין", "קמח", "לתוך", "החרוסת", "ואם", "נתן", "ישרף", "מיד", "לתוך", "החרדל", "ר'", "מאיר", "אומר", "ישרף", "מיד", "וחכמים", "אומרים", "יאכל", "מיד", "אמר", "רב", "הונא", "בריה", "דרב", "יהודה", "אמר", "רב", "נחמן", "אמר", "שמואל", "הלכה", "כדברי", "חכמים", "א\"ל", "רב", "נחמן", "בר", "יצחק", "לרב", "הונא", "בריה", "דרב", "יהודה"]
def context41ap2 : List String := ["לדרב", "כהנא", "דאמר", "רב", "כהנא", "מחלוקת", "לתוך", "החרדל", "אבל", "לתוך", "החרוסת", "דברי", "הכל", "ישרף", "מיד"]
abbrev kahana2155 (haroset meirView : Bool) := haroset || meirView
abbrev uniform2155 (_haroset meirView : Bool) := meirView
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context40bp17.drop 14).take 2 = ["ר'", "מאיר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context40bp17.drop 38).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-huna-b-rav-yehudah» then decide ((context40bp17.drop 42).take 5 = ["לרב", "הונא", "בריה", "דרב", "יהודה"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context41ap2.drop 3).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (h m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-huna-b-rav-yehudah» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 0).take 7 = ["אחרוסת", "קאמר", "מר", "או", "אחרדל", "קאמר", "מר"] ∧
     (words.drop 8).take 3 = ["למאי", "נפקא", "מינה"]) ∧
    (kahana2155 h m ≠ uniform2155 h m ↔ h = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-huna-b-rav-yehudah» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 4).take 3 = ["אחרדל", "קאמר", "מר"]) ∧
    (kahana2155 false m = uniform2155 false m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MustardOrHaroset
