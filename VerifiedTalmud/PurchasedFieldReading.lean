import VerifiedTalmud.Catalog
/-! 26a:5. The scope of the restriction on redeeming a field. -/
namespace Talmud.PurchasedFieldReading
open Catalog

def words : List String := ["אמר", "אביי", "סכינא", "חריפא", "מפסקא", "קראי", "אלא", "אמר", "אביי", "טעמא", "דרבי", "אליעזר", "כדתניא", "לא", "יגאל", "יכול", "לא", "תהא", "נגאלת", "שתהא", "לפניו", "כשדה", "מקנה", "ת\"ל", "עוד", "לכמות", "שהיתה", "אינה", "נגאלת", "אבל", "נגאלת", "שתהא", "לפניו", "כשדה", "מקנה"]

def reading (a b : Person) (original : Bool) :=
  if (a,b) = («abaye»,«rabbi-eliezer-b-hyrcanus») then if original then (words.drop 27).take 2 else (words.drop 30).take 1 else []
theorem contrast : reading «abaye» «rabbi-eliezer-b-hyrcanus» true = ["אינה","נגאלת"] ∧
    reading «abaye» «rabbi-eliezer-b-hyrcanus» false = ["נגאלת"] ∧ (words.drop 21).take 2 = words.drop 33 := by decide
theorem scope (o : Bool) : "אינה" ∈ reading «abaye» «rabbi-eliezer-b-hyrcanus» o ↔ o = true := by cases o <;> decide

end Talmud.PurchasedFieldReading
