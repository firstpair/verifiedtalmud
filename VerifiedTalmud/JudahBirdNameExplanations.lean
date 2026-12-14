import VerifiedTalmud.Catalog
/-! 63a:16. Count repetitions of the three-word introduction to each name explanation. Compare the two final two-word spans in the Hebrew text, while checking that the preceding descriptions are distinct. -/
namespace Talmud.JudahBirdNameExplanations
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "החסידה", "זו", "דיה", "לבנה", "למה", "נקרא", "שמה", "חסידה", "שעושה", "חסידות", "עם", "חברותיה", "האנפה", "זו", "דיה", "רגזנית", "למה", "נקרא", "שמה", "אנפה", "שמנאפת", "עם", "חברותיה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 7).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "יהודה"] ∧
     (words.drop 7).take 4 = ["למה", "נקרא", "שמה", "חסידה"] ∧
     (words.drop 19).take 4 = ["למה", "נקרא", "שמה", "אנפה"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 4 = ["שעושה", "חסידות", "עם", "חברותיה"] ∧
     (words.drop 23).take 3 = ["שמנאפת", "עם", "חברותיה"]) ∧
    (((words.drop 11).take 4).drop 2 = ((words.drop 23).take 3).drop 1 ∧ ((words.drop 12).take 1) ≠ ((words.drop 23).take 1)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudahBirdNameExplanations
