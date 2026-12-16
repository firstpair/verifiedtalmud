import VerifiedTalmud.Catalog
/-! 7a:18. Avira sometimes transmits in the name of Ami and sometimes in the name of Asi. Preserve the two readings without assigning a numbered namesake to Asi. The alternative attributions introduce a common exposition. The second word in each source phrase distinguishes the two readings. -/
namespace Talmud.AvirasAlternatingReportsOfTheCrown
open Catalog

def words : List String := ["מאי", "זאת", "לא", "זאת", "דרש", "ר'", "עוירא", "זימנין", "א\"ל", "משמיה", "דרב", "אמי", "וזימנין", "א\"ל", "משמיה", "דרב", "אסי", "בשעה", "שאמר", "הקב\"ה", "לישראל", "הסר", "המצנפת", "והרם", "העטרה", "אמרו", "מלאכי", "השרת", "לפני", "הקב\"ה", "רבש\"ע", "זאת", "להן", "לישראל", "שהקדימו", "לפניך", "בסיני", "נעשה", "לנשמע"]

abbrev report104 (ami : Bool) := if ami then (words.drop 10).take 2 else (words.drop 15).take 2

def inPassage (p : Person) : Bool :=
  if p = «rav-avira» then decide ((words.drop 5).take 2 = ["ר'", "עוירא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 10).take 2 = ["דרב", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rav-avira» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 4).take 3 = ["דרש", "ר'", "עוירא"] ∧
     (words.drop 7).take 5 = ["זימנין", "א\"ל", "משמיה", "דרב", "אמי"] ∧
     (words.drop 12).take 5 = ["וזימנין", "א\"ל", "משמיה", "דרב", "אסי"]) ∧
    (report104 true ≠ report104 false ∧ (report104 true).head? = (report104 false).head?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-avira» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 9).take 3 = ["משמיה", "דרב", "אמי"] ∧
     (words.drop 14).take 3 = ["משמיה", "דרב", "אסי"] ∧
     (words.drop 34).take 5 = ["שהקדימו", "לפניך", "בסיני", "נעשה", "לנשמע"]) ∧
    ((report104 a)[1]? = (report104 b)[1]? ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AvirasAlternatingReportsOfTheCrown
