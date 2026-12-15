import VerifiedTalmud.Catalog
/-! 50a:5–6. The number counts the stones, the flag marks that they lie within the pile’s area. Two in its area are forbidden, three are forbidden even at a distance, and two outside it are not. Rabbi Yishmael is the Tanna rabbi-yishmael-b-elisha. The flag marks that the pile and the two stones are in one area, the number counts the stones. Two stones in one area are forbidden, in two adjacent areas they are permitted. -/
namespace Talmud.StonesNearTheMercuryPile
open Catalog

def paragraph5 : List String := ["וסבר", "ר'", "ישמעאל", "שתים", "מותרות", "והתניא", "ר'", "ישמעאל", "אומר", "שתים", "בתפיסה", "לו", "אסורות", "שלש", "אפילו", "מרוחקות", "אסורות"]
def paragraph6 : List String := ["אמר", "רבא", "לא", "קשיא", "כאן", "בתפיסה", "אחת", "כאן", "בשתי", "תפיסות", "וה\"ד", "דאיכא", "גובהה", "ביני", "וביני"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbiddenStones (n : Nat) (inArea : Bool) : Bool := decide (3 ≤ n) || (decide (2 ≤ n) && inArea)
abbrev twoForbidden (sameArea : Bool) (count : Nat) : Bool := sameArea && decide (count = 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 1 = ["ישמעאל"]) else
  if p = «rava» then decide ((words.drop 17).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 4 = ["שתים", "בתפיסה", "לו", "אסורות"]) ∧
    (forbiddenStones 3 a = true ∧ forbiddenStones 2 true = true ∧ forbiddenStones 2 false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 6 = ["כאן", "בתפיסה", "אחת", "כאן", "בשתי", "תפיסות"]) ∧
    (twoForbidden s 2 = s ∧ twoForbidden s 3 = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StonesNearTheMercuryPile
