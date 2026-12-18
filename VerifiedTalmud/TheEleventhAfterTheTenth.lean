import VerifiedTalmud.Catalog
/-! 61a:5–6. Bekhorot 61a:4 introduces the evidence about Judah’s position. Consider only the two mistaken designations adjacent to the tenth. The analogy requires the original to precede the substitute. Pair positions equidistant from ten. The temporal test singles out the later member of the adjacent pair. -/
namespace Talmud.TheEleventhAfterTheTenth
open Catalog

def paragraph5 : List String := ["ועוד", "דתניא", "(ויקרא", "ג,", "א)", "אם", "מן", "הבקר", "לרבות", "אחד", "עשר", "לשלמים"]
def paragraph6 : List String := ["יכול", "שאני", "מרבה", "אף", "התשיעי", "אמרת", "וכי", "הקדש", "לפניו", "מקדש", "או", "לאחריו", "מקדש", "הוי", "אומר", "לאחריו", "מקדש"]

def words : List String := paragraph5 ++ paragraph6
def context61ap4 : List String := ["וכי", "תימא", "ר\"מ", "למאי", "דסבירא", "ליה", "קאמר", "והתניא", "אין", "בין", "אחד", "עשר", "לשלמים", "אלא", "שזה", "עושה", "קדושה", "ליקרב", "וזה", "אין", "עושה", "קדושה", "ליקרב", "דברי", "ר'", "יהודה", "קדוש", "ליקרב", "הוא", "דלא", "הוא", "עביד", "הא", "איהו", "גופיה", "קריב"]
abbrev later1954 (n : Nat) := (n = 9 ∨ n = 11) ∧ 10 < n
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context61ap4.drop 24).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 4 = ["לרבות", "אחד", "עשר", "לשלמים"] ∧
     (words.drop 12).take 5 = ["יכול", "שאני", "מרבה", "אף", "התשיעי"] ∧
     (words.drop 25).take 4 = ["הוי", "אומר", "לאחריו", "מקדש"]) ∧
    (later1954 n ↔ n = 11) := by
  refine ⟨by decide, ?_⟩
  unfold later1954
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 7 = ["וכי", "הקדש", "לפניו", "מקדש", "או", "לאחריו", "מקדש"]) ∧
    (a+b = 20 → a < b → (later1954 b ↔ a = 9)) := by
  refine ⟨by decide, ?_⟩
  unfold later1954
  omega

end Talmud.TheEleventhAfterTheTenth
