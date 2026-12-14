import VerifiedTalmud.Catalog
/-! 5a:3–5. Number the days of Nisan. Rabbi Yehuda: until Passover has passed, taken as its last day, the twenty-first; Rabbi Meir: until Nisan ends, its thirtieth day. The day numbers are the modeling assumption. Number the months from Nisan (1) to Marḥeshvan (8). The first rain usually falls in Marḥeshvan, as Rav Naḥman (taken to be Rav Naḥman bar Yaakov) objects; Rabbi Yitzḥak answers in Rabbi Yoḥanan’s name that in Joel’s year it first fell on the first of Nisan. -/
namespace Talmud.FirstRainInNisanForJoel
open Catalog

def paragraph3 : List String := ["מתני׳", "עד", "מתי", "שואלין", "את", "הגשמים", "ר'", "יהודה", "אומר", "עד", "שיעבור", "הפסח", "ר'", "מאיר", "אומר", "עד", "שיצא", "ניסן", "שנאמר", "(יואל", "ב,", "כג)", "ויורד", "לכם", "גשם", "יורה", "ומלקוש", "בראשון:"]
def paragraph4 : List String := ["גמ׳", "א\"ל", "רב", "נחמן", "לר'", "יצחק", "יורה", "בניסן", "יורה", "במרחשון", "הוא", "(דתנן)", "יורה", "במרחשון", "ומלקוש", "בניסן", "א\"ל", "הכי", "אמר", "רבי", "יוחנן", "בימי", "יואל", "בן", "פתואל", "נתקיים", "מקרא", "זה", "דכתיב", "ביה", "(יואל", "א,", "ד)", "יתר", "הגזם", "אכל", "הארבה", "וגו'", "אותה", "שנה", "יצא", "אדר", "ולא", "ירדו", "גשמים", "ירדה", "להם", "רביעה", "ראשונה", "באחד", "בניסן"]
def paragraph5 : List String := ["אמר", "להם", "נביא", "לישראל", "צאו", "וזרעו", "אמרו", "לו", "מי", "שיש", "לו", "קב", "חטים", "או", "קבים", "שעורין", "יאכלנו", "ויחיה", "או", "יזרענו", "וימות", "אמר", "להם", "אעפ\"כ", "צאו", "וזרעו", "נעשה", "להם", "נס", "ונתגלה", "להם", "מה", "שבכתלין", "ומה", "שבחורי", "נמלים"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev lastDayToAsk (p : Person) : Nat := if p = «rabbi-meir» then 30 else if p = «rabbi-yehudah-b-ilai» then 21 else 0
abbrev firstRainMonth (joelsYear : Bool) : Nat := if joelsYear then 1 else 8

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «rabbi-meir» then decide ((words.drop 12).take 3 = ["ר'", "מאיר", "אומר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 30).take 2 = ["רב", "נחמן"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 32).take 2 = ["לר'", "יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 47).take 3 = ["רבי", "יוחנן", "בימי"]) else
  if p = «yoel» then decide ((words.drop 50).take 3 = ["יואל", "בן", "פתואל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yoel» = true ∧
     (words.drop 9).take 3 = ["עד", "שיעבור", "הפסח"]) ∧
    (lastDayToAsk «rabbi-yehudah-b-ilai» = 21 ∧ lastDayToAsk «rabbi-meir» = 30) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yoel» = true ∧
     (words.drop 73).take 6 = ["ירדה", "להם", "רביעה", "ראשונה", "באחד", "בניסן"]) ∧
    (firstRainMonth true = 1 ∧ firstRainMonth false = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstRainInNisanForJoel
