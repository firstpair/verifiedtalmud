import VerifiedTalmud.Catalog
/-! 48a:23–25. The first flag records that the outer courtyards placed their eruv in the middle one, the second that it was kept in one place. This is Rav Yehuda’s case. Rav Sheshet allows the eruv to be in the middle courtyard. The model requires a single shared deposit before treating them as one. -/
namespace Talmud.MiddleCourtyardEruv
open Catalog

def paragraph23 : List String := ["ושתים", "החיצונות", "כו':", "ואמאי", "כיון", "דערבי", "להו", "חיצונות", "בהדי", "אמצעית", "הויא", "להו", "חדא"]
def paragraph24 : List String := ["אמר", "רב", "יהודה", "כגון", "שנתנה", "אמצעית", "עירובה", "בזו", "ועירובה", "בזו"]
def paragraph25 : List String := ["ורב", "ששת", "אמר", "אפילו", "תימא", "שנתנו", "עירובן", "באמצעית", "כגון", "שנתנוהו"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev merged (inMiddle together : Bool) := inMiddle && together

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 15).take 1 = ["יהודה"]) else
  if p = «rav-sheshet» then decide ((words.drop 24).take 1 = ["ששת"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 16).take 7 = ["כגון", "שנתנה", "אמצעית", "עירובה", "בזו", "ועירובה", "בזו"]) ∧
    (merged false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 26).take 5 = ["אפילו", "תימא", "שנתנו", "עירובן", "באמצעית"]) ∧
    (merged m t = true ↔ m = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

end Talmud.MiddleCourtyardEruv
