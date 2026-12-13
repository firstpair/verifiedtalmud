import VerifiedTalmud.Catalog
/-! 112b:10. Rav Hisda’s two cases of teruma within the condemned city. -/
namespace Talmud.TerumaInTheCity
open Catalog

def words : List String := ["תרומות", "ירקבו:", "אמר", "רב", "חסדא", "ל\"ש", "אלא", "תרומה", "ביד", "ישראל", "אבל", "תרומה", "ביד", "כהן", "כיון", "דממוניה", "הוא", "תשרף"]

def named (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 2 = ["רב", "חסדא"]) else
  false
def decay (delivered : Bool) := !delivered
def burn (delivered : Bool) := delivered

theorem exclusive (d : Bool) :
    named «rav-chisda» = true ∧
    (words.drop 0).take 2 = ["תרומות", "ירקבו:"] ∧
    (words.drop 10).take 4 = ["אבל", "תרומה", "ביד", "כהן"] ∧
    (¬ (decay d = true ∧ burn d = true)) := by
  cases d <;> decide

theorem choice (d : Bool) :
    named «rav-chisda» = true ∧
    (words.drop 7).take 3 = ["תרומה", "ביד", "ישראל"] ∧
    (words.drop 14).take 4 = ["כיון", "דממוניה", "הוא", "תשרף"] ∧
    (decay d = true ∨ burn d = true) := by
  cases d <;> decide

end Talmud.TerumaInTheCity
