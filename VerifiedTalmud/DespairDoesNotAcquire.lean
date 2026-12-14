import VerifiedTalmud.Catalog
/-! 66a:11–12. The first flag marks a view on which despair acquires. Rav Yosef denies it even at the rabbinic level. Acquisition needs both a view that despair acquires and actual despair. The objection itself is not decided here. -/
namespace Talmud.DespairDoesNotAcquire
open Catalog

def paragraph11 : List String := ["ורב", "יוסף", "אמר", "יאוש", "אינו", "קונה", "ואפילו", "מדרבנן:"]
def paragraph12 : List String := ["איתיביה", "רב", "יוסף", "לרבה", "גזל", "חמץ", "ועבר", "עליו", "הפסח"]

def words : List String := paragraph11 ++ paragraph12
abbrev acquiresBy (holdsDespairAcquires despaired : Bool) := holdsDespairAcquires && despaired

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["ורב", "יוסף", "אמר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 1 = ["לרבה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 5 = ["יאוש", "אינו", "קונה", "ואפילו", "מדרבנן:"]) ∧
    (acquiresBy false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (v d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 5 = ["גזל", "חמץ", "ועבר", "עליו", "הפסח"]) ∧
    (acquiresBy v d = true ↔ v = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases d <;> decide

end Talmud.DespairDoesNotAcquire
