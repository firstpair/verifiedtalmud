import VerifiedTalmud.Catalog
/-! 80a:12. The first flag marks a law given to Moses at Sinai, the second the court of Jabez. They are a law from Sinai; others say the court of Jabez instituted them. The first flag marks that the measures were forgotten, the second that they were established again. They were forgotten and Jabez’s court restored them. -/
namespace Talmud.MeasuresForgottenAndRestored
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "שיעורין", "של", "עונשין", "הלכה", "למשה", "מסיני", "אחרים", "אומרים", "בית", "דינו", "של", "יעבץ", "תיקנום", "והכתיב", "(ויקרא", "כז,", "לד)", "אלה", "המצות", "שאין", "נביא", "רשאי", "לחדש", "דבר", "מעתה", "אלא", "שכחום", "וחזרו", "ויסדום"]

abbrev fromSinai (sinai restoredByJabez : Bool) : Bool := sinai || restoredByJabez
abbrev restored (forgotten reestablished : Bool) : Bool := !forgotten || reestablished

def inPassage (p : Person) : Bool :=
  if p = «yavets» then decide ((words.drop 14).take 1 = ["יעבץ"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «yavets» = true ∧
     (words.drop 3).take 6 = ["שיעורין", "של", "עונשין", "הלכה", "למשה", "מסיני"]) ∧
    (fromSinai true j = true ∧ fromSinai false j = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (r : Bool) :
    (inPassage «yavets» = true ∧
     (words.drop 28).take 4 = ["אלא", "שכחום", "וחזרו", "ויסדום"]) ∧
    (restored true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MeasuresForgottenAndRestored
