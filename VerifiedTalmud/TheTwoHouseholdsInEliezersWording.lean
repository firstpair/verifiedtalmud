import VerifiedTalmud.Catalog
/-! 51a:23–25. The question concerns Eliezer’s two expressions. After the literal reading is challenged, the first is taken to mean under her father’s authority during betrothal. The second refers to the married state under the authority of the other household. Both labels are governed by the same word for authority. -/
namespace Talmud.TheTwoHouseholdsInEliezersWording
open Catalog

def paragraph23 : List String := ["ר\"א", "אומר", "את", "אביה", "בשריפה", "ואת", "חמיה", "בסקילה", "מאי", "את", "אביה", "ואת", "חמיה"]
def paragraph24 : List String := ["אילימא", "את", "אביה", "מאביה", "ואת", "חמיה", "מחמיה", "מאי", "איריא", "בת", "כהן", "אפילו", "בת", "ישראל", "נמי", "בתו", "בשריפה", "וכלתו", "בסקילה"]
def paragraph25 : List String := ["אלא", "את", "אביה", "ברשות", "אביה", "ואת", "חמיה", "ברשות", "חמיה"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev authority117 (married : Bool) := if married then paragraph25[8]! else paragraph25[4]!

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 2 = ["ר\"א", "אומר"] ∧
     (words.drop 8).take 5 = ["מאי", "את", "אביה", "ואת", "חמיה"] ∧
     (words.drop 32).take 5 = ["אלא", "את", "אביה", "ברשות", "אביה"]) ∧
    (authority117 false = "אביה" ∧ paragraph25[3]? = some "ברשות") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 37).take 4 = ["ואת", "חמיה", "ברשות", "חמיה"]) ∧
    ((authority117 m = "חמיה" ↔ m = true) ∧ paragraph25[7]? = paragraph25[3]?) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheTwoHouseholdsInEliezersWording
