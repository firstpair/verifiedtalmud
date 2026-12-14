import VerifiedTalmud.Catalog
/-! 9b:5–7. The number counts the restrictive phrases applied to the blind. Two restrictions in a row include. -/
namespace Talmud.BlindKillerAndExile
open Catalog

def paragraph5 : List String := ["גמ׳", "ת\"ר", "(במדבר", "לה,", "כג)", "בלא", "ראות", "פרט", "לסומא", "דברי", "רבי", "יהודה", "רבי", "מאיר", "אומר", "בלא", "ראות", "לרבות", "את", "הסומא"]
def paragraph6 : List String := ["מאי", "טעמא", "דרבי", "יהודה", "דכתיב", "(דברים", "יט,", "ה)", "ואשר", "יבא", "את", "רעהו", "ביער", "אפילו", "סומא", "אתא", "בלא", "ראות", "מעטיה"]
def paragraph7 : List String := ["ורבי", "מאיר", "בלא", "ראות", "למעט", "בבלי", "דעת", "למעט", "הוי", "מיעוט", "אחר", "מיעוט", "ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev exiled (blind : Bool) (restrictions : Nat) := !blind || restrictions == 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 12).take 3 = ["רבי", "מאיר", "אומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 7 = ["בלא", "ראות", "פרט", "לסומא", "דברי", "רבי", "יהודה"]) ∧
    (exiled b 1 = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 51).take 6 = ["ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות"]) ∧
    (exiled b 2 = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BlindKillerAndExile
