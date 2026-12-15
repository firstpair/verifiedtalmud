import VerifiedTalmud.Catalog
/-! 27b:6. The number is the degree of impurity, the flag the verse’s word “will be impure” (yitma). A loaf of second degree imparts third-degree impurity. The verse does not say “is impure” but “will make impure”; without that reading the second degree would pass nothing on. -/
namespace Talmud.ThirdLoafFromYitma
open Catalog

def words : List String := ["בו", "ביום", "דרש", "ר'", "עקיבא", "(ויקרא", "יא,", "לג)", "וכלי", "חרש", "אשר", "יפול", "מהם", "אל", "תוכו", "כל", "אשר", "בתוכו", "יטמא", "אינו", "אומר", "טמא", "אלא", "יטמא", "לטמא", "אחרים", "למד", "על", "ככר", "שני", "שמטמא", "את", "השלישי"]

abbrev imparts (degree : Nat) (verseYitma : Bool) : Nat := if verseYitma then degree + 1 else degree

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 26).take 7 = ["למד", "על", "ככר", "שני", "שמטמא", "את", "השלישי"]) ∧
    (imparts 2 true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 5 = ["אינו", "אומר", "טמא", "אלא", "יטמא"]) ∧
    (imparts 2 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdLoafFromYitma
