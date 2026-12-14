import VerifiedTalmud.Catalog
/-! 110a:3–5. The flags mark that he saw the marketplace between the cups and that he is setting out afterwards. Rav Ashi reports the practice of Rav Ḥananya bar Bivi, who has no catalog entry. It applies only to one setting out. Rabbi Zeira adds sleep and Rav Pappa the privy as like setting out; Rava, Abaye and Rav Naḥman bar Yitzḥak are cited for their practice. -/
namespace Talmud.PairsAndGoingOut
open Catalog

def paragraph3 : List String := ["ת\"ר", "שותה", "כפלים", "דמו", "בראשו", "אמר", "רב", "יהודה", "אימתי", "בזמן", "שלא", "ראה", "פני", "השוק", "אבל", "ראה", "פני", "השוק", "הרשות", "בידו", "אמר", "רב", "אשי", "חזינא", "ליה", "לרב", "חנניא", "בר", "ביבי", "דאכל", "כסא", "הוה", "נפיק", "וחזי", "אפי", "שוקא"]
def paragraph4 : List String := ["ולא", "אמרן", "אלא", "לצאת", "לדרך", "אבל", "בביתו", "לא", "אמר", "ר'", "זירא", "ולישן", "כלצאת", "לדרך", "דמי", "אמר", "רב", "פפא", "ולצאת", "לבית", "הכסא", "כלצאת", "לדרך", "דמי", "ובביתו", "לא", "והא", "רבא", "מני", "כשורי"]
def paragraph5 : List String := ["ואביי", "כי", "שתי", "חד", "כסא", "מנקיט", "ליה", "אימיה", "תרי", "כסי", "בתרי", "ידיה", "ורב", "נחמן", "בר", "יצחק", "כי", "הוה", "שתי", "תרי", "כסי", "מנקיט", "ליה", "שמעיה", "חד", "כסא", "חד", "כסא", "מנקיט", "ליה", "תרי", "כסי", "בתרי", "ידיה", "אדם", "חשוב", "שאני"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev danger (sawMarket goingOut : Bool) := !sawMarket && goingOut

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-ashi» then decide ((words.drop 20).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rav-zera» then decide ((words.drop 46).take 2 = ["זירא", "ולישן"]) else
  if p = «rav-pappa» then decide ((words.drop 51).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 62).take 2 = ["והא", "רבא"]) else
  if p = «abaye» then decide ((words.drop 66).take 3 = ["ואביי", "כי", "שתי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 78).take 4 = ["ורב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 9).take 5 = ["בזמן", "שלא", "ראה", "פני", "השוק"]) ∧
    (danger s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 36).take 8 = ["ולא", "אמרן", "אלא", "לצאת", "לדרך", "אבל", "בביתו", "לא"]) ∧
    (danger false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PairsAndGoingOut
