import VerifiedTalmud.Catalog
/-! 41a:2–4. The first flag marks secondary produce, the second a transfer by purchase rather than redemption. In the first version secondary produce takes sanctity either way, and the dispute is about original produce. In the second version original produce passes sanctity by purchase and not by redemption, and the dispute is about secondary produce. -/
namespace Talmud.SabbaticalSanctityBySale
open Catalog

def paragraph2 : List String := ["אמר", "רב", "אשי", "מחלוקת", "בפרי", "ראשון", "אבל", "בפרי", "שני", "דברי", "הכל", "בין", "דרך", "מקח", "בין", "דרך", "חילול", "והא", "דקתני", "לקח", "לקח", "איידי", "דתנא", "רישא", "לקח", "תנא", "נמי", "סיפא", "לקח"]
def paragraph3 : List String := ["איתיביה", "רבינא", "לרב", "אשי", "מי", "שיש", "לו", "סלע", "של", "שביעית", "וביקש", "ליקח", "בו", "חלוק", "כיצד", "יעשה", "ילך", "אצל", "חנווני", "הרגיל", "אצלו", "ואומר", "לו", "תן", "לי", "בסלע", "פירות", "ונותן", "לו", "וחוזר", "ואומר", "לו", "הרי", "פירות", "הללו", "נתונים", "לך", "במתנה", "והוא", "אומר", "לו", "הא", "לך", "סלע", "זו", "במתנה", "והלה", "לוקח", "בהן", "מה", "שירצה", "והא", "הכא", "דפרי", "שני", "הוא", "וקתני", "דרך", "מקח", "אין", "דרך", "חילול", "לא"]
def paragraph4 : List String := ["אלא", "א\"ר", "אשי", "מחלוקת", "בפרי", "שני", "אבל", "בפרי", "ראשון", "ד\"ה", "דרך", "מקח", "אין", "דרך", "חילול", "לא", "והא", "דקתני", "אחד", "שביעית", "ואחד", "מעשר", "שני", "מאי", "שביעית", "דמי", "שביעית"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev agreedFirstVersion (secondary _byPurchase : Bool) := secondary
abbrev agreedSecondVersion (secondary byPurchase : Bool) := !secondary && byPurchase

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["אמר", "רב", "אשי", "מחלוקת"]) else
  if p = «ravina-(i)» then decide ((words.drop 29).take 4 = ["איתיביה", "רבינא", "לרב", "אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 6).take 11 = ["אבל", "בפרי", "שני", "דברי", "הכל", "בין", "דרך", "מקח", "בין", "דרך", "חילול"]) ∧
    (agreedFirstVersion true p = true ∧ agreedFirstVersion false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 86).take 6 = ["דרך", "מקח", "אין", "דרך", "חילול", "לא"]) ∧
    (agreedSecondVersion false true = true ∧ agreedSecondVersion false false = false ∧ agreedSecondVersion true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SabbaticalSanctityBySale
