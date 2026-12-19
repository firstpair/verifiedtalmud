import VerifiedTalmud.Catalog
/-! 16a:10. In the list transmitted by Shmuel bar Naḥmani from Rabbi Yoḥanan at 16a:5, the two Chronicles passages illustrate arrogance. The first verse by itself supplies only the trait. The aligned account of Uzziah adds the mark on the forehead. This checks the two premises of the textual example without asserting medical causation. -/
namespace Talmud.ArroganceChroniclesProof
open Catalog

def words : List String := ["ועל", "גסות", "הרוח", "דכתיב", "(דברי", "הימים", "ב", "כ״ו,", "טז)", "ובחזקתו", "גבה", "לבו", "עד", "להשחית", "וימעול", "בה'", "אלהיו", "(דברי", "הימים", "ב", "כ״ו,", "יט)", "והצרעת", "זרחה", "במצחו"]

def context16ap5 : List String := ["א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יוחנן", "על", "שבעה", "דברים", "נגעים", "באין", "על", "לשון", "הרע", "ועל", "שפיכות", "דמים", "ועל", "שבועת", "שוא", "ועל", "גילוי", "עריות", "ועל", "גסות", "הרוח", "ועל", "הגזל", "ועל", "צרות", "העין"]
def supportsExample (pride mark : Bool) := pride && mark
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((context16ap5.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context16ap5.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["ועל", "גסות", "הרוח"] ∧
     (words.drop 10).take 4 = ["גבה", "לבו", "עד", "להשחית"]) ∧
    (supportsExample true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p m : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 3 = ["והצרעת", "זרחה", "במצחו"]) ∧
    (supportsExample p m = true ↔ p = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.ArroganceChroniclesProof
