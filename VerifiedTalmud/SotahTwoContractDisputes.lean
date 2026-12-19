import VerifiedTalmud.Catalog
/-! 24a:4–5. The death of a husband and the temporary separation of a couple are distinct cases. -/
namespace Talmud.SotahTwoContractDisputes
open Catalog

def paragraph4 : List String := ["מתו", "בעליהן", "עד", "שלא", "שתו", "בש\"א", "נוטלות", "כתובה", "ולא", "שותות", "ובה\"א", "או", "שותות", "או", "לא", "נוטלות", "כתובתן"]
def paragraph5 : List String := ["מעוברת", "חבירו", "ומניקת", "חבירו", "לא", "שותות", "ולא", "נוטלות", "כתובה", "דברי", "ר\"מ", "וחכ\"א", "יכול", "הוא", "להפרישה", "ולהחזירה", "לאחר", "זמן"]

def words : List String := paragraph4 ++ paragraph5
def collectWithoutDrinking (shammai : Bool) := shammai
def deferredReturn (meir : Bool) := !meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 26).take 2 = ["דברי", "ר\"מ"]) else
  false

theorem textualCase  :
    ((words.drop 0).take 5 = ["מתו", "בעליהן", "עד", "שלא", "שתו"] ∧
     (words.drop 5).take 5 = ["בש\"א", "נוטלות", "כתובה", "ולא", "שותות"] ∧
     (words.drop 10).take 7 = ["ובה\"א", "או", "שותות", "או", "לא", "נוטלות", "כתובתן"]) ∧
    (collectWithoutDrinking true = true ∧ collectWithoutDrinking false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (meir : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 4 = ["מעוברת", "חבירו", "ומניקת", "חבירו"] ∧
     (words.drop 26).take 9 = ["דברי", "ר\"מ", "וחכ\"א", "יכול", "הוא", "להפרישה", "ולהחזירה", "לאחר", "זמן"]) ∧
    (deferredReturn meir = true ↔ meir = false) := by
  refine ⟨by decide, ?_⟩
  cases meir <;> decide

end Talmud.SotahTwoContractDisputes
