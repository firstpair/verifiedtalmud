import VerifiedTalmud.Catalog
/-! 56b:2. Apply the Pythagorean formula to the two side lengths. Squared distances allow an exact comparison without rounding the diagonal. Compare the square of the diagonal with the squares of 2828 and 2829 cubits. This is a geometric consequence of the stated dimensions. -/
namespace Talmud.TheSquaredDistanceToTheCorner
open Catalog

def words : List String := ["וכשהוא", "מודד", "לא", "ימדוד", "מאמצע", "הקרן", "אלפים", "אמה", "מפני", "שהוא", "מפסיד", "את", "הזויות", "אלא", "מביא", "טבלא", "מרובעת:", "שהיא", "אלפים", "אמה", "על", "אלפים", "אמה", "ומניחה", "בקרן", "באלכסונה"]

abbrev squared107 (x y : Nat) := x*x + y*y

theorem textualCase  :
    ((words.drop 2).take 6 = ["לא", "ימדוד", "מאמצע", "הקרן", "אלפים", "אמה"] ∧
     (words.drop 15).take 8 = ["טבלא", "מרובעת:", "שהיא", "אלפים", "אמה", "על", "אלפים", "אמה"]) ∧
    (squared107 2000 2000 = 8000000 ∧ squared107 2000 2000 > 2000 * 2000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["מפני", "שהוא", "מפסיד", "את", "הזויות"] ∧
     (words.drop 23).take 3 = ["ומניחה", "בקרן", "באלכסונה"]) ∧
    (2828 * 2828 < squared107 2000 2000 ∧ squared107 2000 2000 < 2829 * 2829) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSquaredDistanceToTheCorner
