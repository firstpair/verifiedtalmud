import VerifiedTalmud.Catalog
/-! 22a:11–13. The first flag marks four cubits beside the altar, the second that the priest reached them first. Rav Pappa is certain they are not the four cubits on the ground, and (paragraph 12) not some four in the middle: they are the four beside the altar. Rav Pappa asks whether the four include the cubit of the base and the cubit of the ledge; if they do, only two of them lie on the ramp itself. -/
namespace Talmud.FourCubitsBesideTheAltar
open Catalog

def paragraph11 : List String := ["ובזמן", "שהן", "מרובין", "וכו'", "אמר", "רב", "פפא", "פשיטא", "לי", "ארבע", "אמות", "דארעא", "לא", "רצין", "ועולין", "בכבש", "תנן", "קמייתא", "נמי", "לא", "רצין", "ועולין", "בכבש", "תנן", "והדר", "כל", "הקודם", "את", "חבירו"]
def paragraph12 : List String := ["דביני", "ביני", "נמי", "לא", "דלא", "מסיימא", "מילתא", "פשיטא", "לי", "דגבי", "מזבח", "תנן"]
def paragraph13 : List String := ["בעי", "רב", "פפא", "ארבע", "אמות", "שאמרו", "בהדיה", "אמה", "יסוד", "ואמה", "סובב"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev wins (nearAltar firstToReach : Bool) : Bool := nearAltar && firstToReach
abbrev rampCubits (includesBaseAndLedge : Bool) : Nat := if includesBaseAndLedge then 4 - 1 - 1 else 4

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 41).take 3 = ["בעי", "רב", "פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 4 = ["ארבע", "אמות", "דארעא", "לא"]) ∧
    (wins false f = false ∧ wins true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 47).take 5 = ["בהדיה", "אמה", "יסוד", "ואמה", "סובב"]) ∧
    (rampCubits true = 2 ∧ rampCubits false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourCubitsBesideTheAltar
