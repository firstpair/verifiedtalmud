import VerifiedTalmud.Catalog
/-! 85a:20. Rav Yosef’s three series of fasts total 180. The series associated with his grandchildren exceeds the two earlier series combined by twenty. Counting only the completion of the reported series, exactly two assurances have been reached from the eightieth through the hundred and seventy-ninth fast. -/
namespace Talmud.YosefAndThreeGenerationsOfFasts
open Catalog

def words : List String := ["רב", "יוסף", "יתיב", "ארבעין", "תעניתא", "ואקריוהו", "לא", "ימושו", "מפיך", "יתיב", "ארבעים", "תעניתא", "אחריני", "ואקריוהו", "לא", "ימושו", "מפיך", "ומפי", "זרעך", "יתיב", "מאה", "תעניתא", "אחריני", "אתא", "ואקריוהו", "לא", "ימושו", "מפיך", "ומפי", "זרעך", "ומפי", "זרע", "זרעך", "אמר", "מכאן", "ואילך", "לא", "צריכנא", "תורה", "מחזרת", "על", "אכסניא", "שלה"]

def completed (n : Nat) := (if n ≥ 40 then 1 else 0) + (if n ≥ 80 then 1 else 0) + (if n ≥ 180 then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 3 = ["יתיב", "ארבעין", "תעניתא"] ∧
     (words.drop 9).take 4 = ["יתיב", "ארבעים", "תעניתא", "אחריני"] ∧
     (words.drop 19).take 4 = ["יתיב", "מאה", "תעניתא", "אחריני"]) ∧
    (a = 40 → b = 40 → c = 100 → a+b+c = 180 ∧ c = a+b+20) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 17).take 2 = ["ומפי", "זרעך"] ∧
     (words.drop 30).take 3 = ["ומפי", "זרע", "זרעך"]) ∧
    (completed n = 2 ↔ 80 ≤ n ∧ n < 180) := by
  refine ⟨by decide, ?_⟩
  unfold completed
  split <;> split <;> split <;> omega

end Talmud.YosefAndThreeGenerationsOfFasts
