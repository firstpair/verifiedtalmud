import VerifiedTalmud.Catalog
/-! 26b:15–16. Only if he designated them while it was still day; the flags mark the designation and that they are dry enough to eat. If the fruit is fit, designation is unnecessary; if unfit, designation does not help. The model gives the first horn: designation matters only for fruit not already fit. The flags mark fitness and designation. -/
namespace Talmud.GrapesTakenUpToTheRoofToDry
open Catalog

def paragraph15 : List String := ["ת\"ש", "היה", "אוכל", "בענבים", "והותיר", "והעלן", "לגג", "לעשות", "מהן", "צמוקין", "בתאנים", "והותיר", "והעלן", "לגג", "לעשות", "מהן", "גרוגרות", "לא", "יאכל", "מהן", "עד", "שיזמין", "מבעוד", "יום", "וכן", "אתה", "מוצא", "באפרסקין", "ובחבושין", "ובשאר", "כל", "מיני", "פירות"]
def paragraph16 : List String := ["היכי", "דמי", "אי", "דחזו", "למה", "ליה", "הזמנה", "אי", "דלא", "חזו", "כי", "אזמין", "להו", "מאי", "הוי"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayEat (designated dried : Bool) : Bool := designated && dried
abbrev designationHelps (fit designated : Bool) : Bool := designated && !fit

theorem textualCase (d : Bool) :
    ((words.drop 17).take 7 = ["לא", "יאכל", "מהן", "עד", "שיזמין", "מבעוד", "יום"]) ∧
    (mayEat false d = false ∧ mayEat true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 35).take 5 = ["אי", "דחזו", "למה", "ליה", "הזמנה"]) ∧
    (designationHelps true d = false ∧ designationHelps false true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GrapesTakenUpToTheRoofToDry
