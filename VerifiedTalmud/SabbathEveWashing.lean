import VerifiedTalmud.Catalog
/-! 25b:4–5. Count face, hands and feet as three. Count the bathhouse and the fine bed with its bedding. -/
namespace Talmud.SabbathEveWashing
open Catalog

def paragraph4 : List String := ["מאי", "מצוה", "דאמר", "רב", "יהודה", "אמר", "רב", "כך", "היה", "מנהגו", "של", "ר'", "יהודה", "בר", "אלעאי", "ע\"ש", "מביאים", "לו", "עריבה", "מלאה", "חמין", "ורוחץ", "פניו", "ידיו", "ורגליו", "ומתעטף", "ויושב", "בסדינין", "המצוייצין", "ודומה", "למלאך", "ה'", "צבאות", "והיו", "תלמידיו", "מחבין", "ממנו", "כנפי", "כסותן", "אמר", "להן", "בני", "לא", "כך", "שניתי", "לכם", "סדין", "בציצית", "בית", "שמאי", "פוטרין", "וב\"ה", "מחייבין", "והלכה", "כדברי", "בית", "הלל", "ואינהו", "סברי", "גזירה", "משום", "כסות", "לילה:"]
def paragraph5 : List String := ["(איכה", "ג,", "יז)", "ותזנח", "משלום", "נפשי", "נשיתי", "טובה", "מאי", "ותזנח", "משלום", "נפשי", "אמר", "ר'", "אבהו", "זו", "הדלקת", "נר", "בשבת", "נשיתי", "טובה", "אמר", "רבי", "ירמיה", "זו", "בית", "המרחץ", "(אמר", "רבי", "יוחנן)", "זו", "רחיצת", "ידים", "ורגלים", "בחמין", "ר'", "יצחק", "נפחא", "אמר", "זו", "מטה", "נאה", "וכלים", "נאים", "שעליה", "ר'", "אבא", "אמר", "זו", "מטה", "מוצעת", "ואשה", "מקושטת", "לתלמידי", "חכמים:"]

def words : List String := paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 85).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 99).take 2 = ["יצחק", "נפחא"]) else
  false

theorem textualCase (f h r : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 21).take 4 = ["ורוחץ", "פניו", "ידיו", "ורגליו"]) ∧
    (f = 1 → h = 1 → r = 1 → f + h + r = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 87).take 3 = ["זו", "בית", "המרחץ"] ∧
     (words.drop 102).take 6 = ["זו", "מטה", "נאה", "וכלים", "נאים", "שעליה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SabbathEveWashing
