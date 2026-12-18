import VerifiedTalmud.Catalog
/-! 72a:1–3. At Avodah Zarah 71b:16 Ravina challenges Ashi with Hiyya bar Abba’s report of Yohanan. Model the two proposed explanations as alternatives. The first case allows an appeal to distress. Assume the appeal to the first owner’s distress is unavailable for the second taking. Limit the alternatives to those proposed in the exchange. -/
namespace Talmud.TheSecondTakingAndTheDistressArgument
open Catalog

def paragraph1 : List String := ["ומאי", "לא", "ניתן", "להישבון", "דאינו", "בתורת", "הישבון"]
def paragraph2 : List String := ["אי", "הכי", "אימא", "סיפא", "בא", "חבירו", "ונטלה", "ממנו", "נהרג", "עליה", "בשלמא", "רישא", "משום", "דצעריה", "לישראל", "אלא", "סיפא", "מאי", "עביד"]
def paragraph3 : List String := ["אלא", "ש\"מ", "משיכה", "בעובד", "כוכבים", "קונה", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context71bp16 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ת\"ש", "דאמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "בן", "נח", "נהרג", "על", "פחות", "משוה", "פרוטה", "ולא", "ניתן", "להישבון", "ואי", "אמרת", "משיכה", "בעובד", "כוכבים", "אינה", "קונה", "אמאי", "נהרג"]
abbrev explains1910 (acquired distress : Bool) := acquired || distress
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context71bp16.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((context71bp16.drop 2).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((context71bp16.drop 6).take 4 = ["ר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context71bp16.drop 10).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 3 = ["דאינו", "בתורת", "הישבון"] ∧
     (words.drop 17).take 5 = ["בשלמא", "רישא", "משום", "דצעריה", "לישראל"]) ∧
    (explains1910 true d = explains1910 false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 4 = ["אלא", "סיפא", "מאי", "עביד"] ∧
     (words.drop 26).take 7 = ["אלא", "ש\"מ", "משיכה", "בעובד", "כוכבים", "קונה", "ש\"מ"]) ∧
    ((explains1910 a true = true ∧ explains1910 a false = true) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheSecondTakingAndTheDistressArgument
