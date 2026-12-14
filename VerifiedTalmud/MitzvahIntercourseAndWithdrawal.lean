import VerifiedTalmud.Catalog
/-! 65b:13–14. He performs the mitzva intercourse and withdraws. His heart troubles him and he withdraws. The questioner, Rabbi Abba, is not modeled because the catalog has several entries for that name. -/
namespace Talmud.MitzvahIntercourseAndWithdrawal
open Catalog

def paragraph13 : List String := ["אמר", "עולא", "כי", "הוו", "בה", "ר'", "יוחנן", "ור\"ל", "בתינוקת", "לא", "הוו", "מסקי", "מינה", "אלא", "כדמסיק", "תעלא", "מבי", "כרבא", "ומסיימי", "בה", "הכי", "בועל", "בעילת", "מצוה", "ופורש"]
def paragraph14 : List String := ["א\"ל", "ר'", "אבא", "לרב", "אשי", "אלא", "מעתה", "בעל", "נפש", "לא", "יגמור", "ביאתו", "א\"ל", "א\"כ", "לבו", "נוקפו", "ופורש"]

def words : List String := paragraph13 ++ paragraph14
abbrev withdraws (mitzvahDone heartTroubles : Bool) := mitzvahDone || heartTroubles

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 1 = ["ור\"ל"]) else
  if p = «rav-ashi» then decide ((words.drop 29).take 1 = ["אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 7 = ["ומסיימי", "בה", "הכי", "בועל", "בעילת", "מצוה", "ופורש"]) ∧
    (withdraws true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 3 = ["לבו", "נוקפו", "ופורש"]) ∧
    (withdraws m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MitzvahIntercourseAndWithdrawal
