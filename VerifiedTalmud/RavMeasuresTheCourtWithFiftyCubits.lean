import VerifiedTalmud.Catalog
/-! 58a:3. In whole lengths of the stipulated fifty-cubit rope, the quoted length and breadth determine exactly two and one respectively. For a rectangle with the two stated sides, measuring both pairs of sides exactly requires six rope lengths. -/
namespace Talmud.RavMeasuresTheCourtWithFiftyCubits
open Catalog

def words : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "רב", "יהודה", "אמר", "רב", "דאמר", "קרא", "(שמות", "כז,", "יח)", "ארך", "החצר", "מאה", "באמה", "ורוחב", "חמשים", "בחמשים", "אמרה", "תורה", "בחבל", "של", "חמשים", "אמה", "מדוד"]

def ropes (n : Nat) := 50 * n

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "דאמר"]) else
  false

theorem textualCase (l w : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 4 = ["ארך", "החצר", "מאה", "באמה"] ∧
     (words.drop 18).take 3 = ["ורוחב", "חמשים", "בחמשים"] ∧
     (words.drop 23).take 5 = ["בחבל", "של", "חמשים", "אמה", "מדוד"]) ∧
    (ropes l = 100 ∧ ropes w = 50 ↔ l = 2 ∧ w = 1) := by
  refine ⟨by decide, ?_⟩
  unfold ropes
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 2 = ["מאה", "באמה"] ∧
     (words.drop 25).take 3 = ["חמשים", "אמה", "מדוד"]) ∧
    (ropes n = 2 * (100 + 50) ↔ n = 6) := by
  refine ⟨by decide, ?_⟩
  unfold ropes
  omega

end Talmud.RavMeasuresTheCourtWithFiftyCubits
