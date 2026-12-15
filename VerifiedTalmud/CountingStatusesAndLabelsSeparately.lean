import VerifiedTalmud.Catalog
/-! 78a:4–5. Use the proposed reading in which taking and profaning are counted for each applicable status. Count only independently operative statuses on this interpretation. Do not infer that every description adds a status. -/
namespace Talmud.CountingStatusesAndLabelsSeparately
open Catalog

def paragraph4 : List String := ["לא", "שני", "שמות", "על", "זה", "ושני", "שמות", "על", "זה"]
def paragraph5 : List String := ["אי", "הכי", "אימא", "סיפא", "גרושה", "וחלוצה", "אינו", "חייב", "אלא", "על", "אחת", "ה\"ק", "אינו", "חייב", "אלא", "על", "אחת", "ולעולם", "שני", "שמות"]

def words : List String := paragraph4 ++ paragraph5
abbrev labels (statuses : Nat) := statuses * 2

theorem textualCase  :
    ((words.drop 1).take 8 = ["שני", "שמות", "על", "זה", "ושני", "שמות", "על", "זה"]) ∧
    (labels 2 = 4 ∧ labels 2 = labels 1 + labels 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 13).take 7 = ["גרושה", "וחלוצה", "אינו", "חייב", "אלא", "על", "אחת"] ∧
     (words.drop 23).take 6 = ["אלא", "על", "אחת", "ולעולם", "שני", "שמות"]) ∧
    (labels n = 2 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold labels
  omega

end Talmud.CountingStatusesAndLabelsSeparately
