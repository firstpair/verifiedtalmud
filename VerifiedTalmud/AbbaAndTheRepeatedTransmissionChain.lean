import VerifiedTalmud.Catalog
/-! 93a:4–5. Count Shmuel’s mentions in the two paragraphs and compare the seven words before each. After dropping the introductory word and the variable spelling of the title, the same chain leads into three statements. Count the explicit appearances of karet against the three repetitions of the chain. The difference is one. Silence in the third report by itself does not establish a contrary law. -/
namespace Talmud.AbbaAndTheRepeatedTransmissionChain
open Catalog

def paragraph4 : List String := ["אמר", "רבי", "אבא", "אמר", "רב", "יהודה", "אמר", "שמואל", "חלב", "שעל", "המסס", "ובית", "הכוסות", "אסורין", "וענוש", "כרת", "וזהו", "חלב", "שעל", "הקרב", "אמר", "ר'", "אבא", "אמר", "רב", "יהודה", "אמר", "שמואל", "האי", "תרבא", "דקליבוסתא", "אסור", "וענוש", "כרת", "וזהו", "חלב", "שעל", "הכסלים"]
def paragraph5 : List String := ["ואמר", "רבי", "אבא", "אמר", "רב", "יהודה", "אמר", "שמואל", "חוטין", "שביד", "אסורין", "אמר", "רב", "ספרא", "משה", "מי", "אמר", "רחמנא", "לא", "תיכול", "בישרא", "אמר", "רבא", "משה", "מי", "אמר", "רחמנא", "אכול", "דמא", "חתכיה", "ומלחיה", "אפילו", "לקדירה", "נמי", "שפיר", "דמי"]

def words : List String := paragraph4 ++ paragraph5
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def repeated := (words.map letters).zipIdx.filter (fun p => p.1 == "שמואל".toList)
def chains := repeated.map fun p => ((words.drop (p.2-7)).take 8).map letters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 1).take 2 = ["רבי", "אבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  if p = «rav-safra» then decide ((words.drop 50).take 2 = ["רב", "ספרא"]) else
  if p = «rava» then decide ((words.drop 60).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבי", "אבא", "אמר", "רב", "יהודה", "אמר", "שמואל"] ∧
     (words.drop 28).take 3 = ["האי", "תרבא", "דקליבוסתא"] ∧
     (words.drop 46).take 3 = ["חוטין", "שביד", "אסורין"]) ∧
    (chains.length = 3 ∧ (chains.map (fun c => c.drop 2)).eraseDups.length = 1 ∧ (chains.map (fun c => c.drop 1)).eraseDups.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 3 = ["אסורין", "וענוש", "כרת"] ∧
     (words.drop 31).take 3 = ["אסור", "וענוש", "כרת"] ∧
     (words.drop 46).take 3 = ["חוטין", "שביד", "אסורין"]) ∧
    (chains.length = ((words.map letters).filter (· == "כרת".toList)).length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbaAndTheRepeatedTransmissionChain
