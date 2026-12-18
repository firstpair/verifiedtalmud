import VerifiedTalmud.Catalog
/-! 40b:12. Track the scope of the general blessing in this clause only. Vinegar, spoiled dates and locusts are expressly listed, so the list covers even an item of agricultural origin. For an item on the list he withholds a blessing when it results from a curse. Leave other foods and other blessing formulas outside the comparison. -/
namespace Talmud.YehudaAndTheFoodsOfMisfortune
open Catalog

def words : List String := ["מתני׳", "ועל", "דבר", "שאין", "גדולו", "מן", "הארץ", "אומר", "שהכל", "נהיה", "בדברו", "על", "החומץ", "ועל", "הנובלות", "ועל", "הגובאי", "אומר", "שהכל", "נהיה", "בדברו", "ר'", "יהודה", "אומר", "כל", "שהוא", "מין", "קללה", "אין", "מברכין", "עליו"]

abbrev general1476 (ground listed : Bool) := !ground || listed
abbrev bless1476 (ground listed curse : Bool) := general1476 ground listed && !curse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (g l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 10 = ["ועל", "דבר", "שאין", "גדולו", "מן", "הארץ", "אומר", "שהכל", "נהיה", "בדברו"] ∧
     (words.drop 11).take 6 = ["על", "החומץ", "ועל", "הנובלות", "ועל", "הגובאי"]) ∧
    (general1476 g l ≠ (!g) ↔ g = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases l <;> decide

theorem consequence (g c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 7 = ["כל", "שהוא", "מין", "קללה", "אין", "מברכין", "עליו"]) ∧
    (bless1476 g true c ≠ general1476 g true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

end Talmud.YehudaAndTheFoodsOfMisfortune
