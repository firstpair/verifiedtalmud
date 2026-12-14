import VerifiedTalmud.Catalog
/-! 18a:6–7. To the gate of the city; the first flag marks Rabbi Yehuda’s view, the second going to the gate. The first view’s author, written ר״מ, is not named. He does not leave the Sanctuary at all. -/
namespace Talmud.HighPriestAndTheBier
open Catalog

def paragraph6 : List String := ["מת", "לו", "מת", "אינו", "יוצא", "אחר", "המטה", "אלא", "הן", "נכסין", "והוא", "נגלה", "הן", "נגלין", "והוא", "נכסה", "ויוצא", "עמהן", "עד", "פתח", "שער", "העיר", "דברי", "ר\"מ"]
def paragraph7 : List String := ["רבי", "יהודה", "אומר", "אינו", "יוצא", "מן", "המקדש", "משום", "שנאמר", "(ויקרא", "כא,", "יב)", "ומן", "המקדש", "לא", "יצא"]

def words : List String := paragraph6 ++ paragraph7
abbrev leavesTemple (yehudaView toCityGate : Bool) := !yehudaView && toCityGate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 3 = ["יהודה", "אומר", "אינו"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 6 = ["ויוצא", "עמהן", "עד", "פתח", "שער", "העיר"]) ∧
    (leavesTemple false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 4 = ["אינו", "יוצא", "מן", "המקדש"]) ∧
    (leavesTemple true g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.HighPriestAndTheBier
