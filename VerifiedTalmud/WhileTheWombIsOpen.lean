import VerifiedTalmud.Catalog
/-! 128b:23–24. Shabbat is desecrated for her whether or not she says she needs it. The first flag is that the womb is open; the second that she says she needs it. The ruling continues on the next page: then it depends on what she says. The first flag is that the womb is open; the second that she says she needs it. -/
namespace Talmud.WhileTheWombIsOpen
open Catalog

def paragraph23 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "חיה", "כל", "זמן", "שהקבר", "פתוח", "בין", "אמרה", "צריכה", "אני)", "בין", "לא", "אמרה", "צריכה", "אני", "מחללין", "עליה", "את", "השבת"]
def paragraph24 : List String := ["נסתם", "הקבר", "בין", "אמרה"]

def words : List String := paragraph23 ++ paragraph24
abbrev desecrate (wombOpen saysNeed : Bool) : Bool := wombOpen || saysNeed

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 13 = ["בין", "אמרה", "צריכה", "אני)", "בין", "לא", "אמרה", "צריכה", "אני", "מחללין", "עליה", "את", "השבת"]) ∧
    (desecrate true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 4 = ["נסתם", "הקבר", "בין", "אמרה"]) ∧
    (desecrate false true = true ∧ desecrate false false = false ∧ desecrate true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WhileTheWombIsOpen
