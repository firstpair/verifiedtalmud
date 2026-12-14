import VerifiedTalmud.Catalog
/-! 60b:14. Take the patch as a square whose side s is one cubit. Let t be the wall area and r the nonzero area left bare, in the same unit and no larger than the wall. -/
namespace Talmud.UnplasteredSquare
open Catalog

def words : List String := ["אלא", "כך", "אמרו", "חכמים", "סד", "אדם", "את", "ביתו", "בסיד", "ומשייר", "בו", "דבר", "מועט", "וכמה", "אמר", "רב", "יוסף", "אמה", "על", "אמה", "אמר", "רב", "חסדא", "כנגד", "הפתח"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 16).take 1 = ["יוסף"]) else
  if p = «rav-chisda» then decide ((words.drop 22).take 1 = ["חסדא"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 17).take 3 = ["אמה", "על", "אמה"]) ∧
    (s = 1 → 4*s = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r t : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 4 = ["ומשייר", "בו", "דבר", "מועט"]) ∧
    (0 < r → r ≤ t → t - r < t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.UnplasteredSquare
