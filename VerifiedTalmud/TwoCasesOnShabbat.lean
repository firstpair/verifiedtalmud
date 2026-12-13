import VerifiedTalmud.Catalog
/-! 134b:2. Only the two categories in the quoted clause about circumcision on Shabbat. The other category is an unspecified doubt. -/
namespace Talmud.TwoCasesOnShabbat
open Catalog

def words : List String := ["ספק", "ואנדרוגינוס", "אין", "מחללין", "עליו", "את", "השבת", "ורבי", "יהודה", "מתיר", "באנדרוגינוס:"]

def named (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["ורבי", "יהודה"]) else
  false
def permits (yehuda androginos : Bool) := yehuda && androginos

theorem exception (a : Bool) :
    named «rabbi-yehudah-b-ilai» = true ∧
    (words.drop 0).take 7 = ["ספק", "ואנדרוגינוס", "אין", "מחללין", "עליו", "את", "השבת"] ∧
    (words.drop 7).take 4 = ["ורבי", "יהודה", "מתיר", "באנדרוגינוס:"] ∧
    (permits true a ≠ permits false a ↔ a = true) := by
  cases a <;> decide

theorem noExtension (v : Bool) :
    named «rabbi-yehudah-b-ilai» = true ∧
    (words.drop 0).take 2 = ["ספק", "ואנדרוגינוס"] ∧
    (words.drop 9).take 2 = ["מתיר", "באנדרוגינוס:"] ∧
    (permits v false = false) := by
  cases v <;> decide

end Talmud.TwoCasesOnShabbat
