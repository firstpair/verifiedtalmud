import VerifiedTalmud.Catalog
/-! 53a:1–3. The first flag marks a grape the size of a white bean, the second mere budding. Rav Asi equates bosser and gerua, and the Gemara corrects his “white bean” to its size. Hebrew רב אסי is linked to the catalog entry rav-asi (Rav Asi I); the Tanna Rabbi Ilai named in the next paragraph (רבי אילעאי) is not linked. The first flag marks grapes remaining on the trellised vines, the second later-ripening grapes. One eats while trellis grapes remain, and on account of later ones if there are such. -/
namespace Talmud.UnripeGrapeTheSizeOfAWhiteBean
open Catalog

def paragraph1 : List String := ["משיגריעו", "והזיתים", "משיניצו", "ושאר", "כל", "האילנות", "משיוציאו", "ואמר", "רב", "אסי", "הוא", "בוסר", "הוא", "גירוע", "הוא", "פול", "הלבן", "פול", "הלבן", "סלקא", "דעתך", "אלא", "אימא", "שיעורו", "כפול", "הלבן"]
def paragraph2 : List String := ["ומאן", "שמעת", "ליה", "דאמר", "בוסר", "אין", "סמדר", "לא", "רבנן", "וקתני", "שאר", "כל", "האילנות", "משיוציאו", "אלא", "רבי", "אילעאי", "בדניסחני", "קץ"]
def paragraph3 : List String := ["תנו", "רבנן", "אוכלין", "בענבים", "עד", "שיכלו", "דליות", "של", "אוכל", "אם", "יש", "מאוחרות", "מהן", "אוכלין", "עליהן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev reachedBosser (sizeOfWhiteBean _budding : Bool) := sizeOfWhiteBean
abbrev mayEatSabbatical (vineFruitRemains laterOnes : Bool) := vineFruitRemains || laterOnes

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 7).take 3 = ["ואמר", "רב", "אסי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 21).take 5 = ["אלא", "אימא", "שיעורו", "כפול", "הלבן"]) ∧
    (reachedBosser true b = true ∧ reachedBosser false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 47).take 7 = ["אוכלין", "בענבים", "עד", "שיכלו", "דליות", "של", "אוכל"]) ∧
    (mayEatSabbatical true l = true ∧ mayEatSabbatical false true = true ∧ mayEatSabbatical false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.UnripeGrapeTheSizeOfAWhiteBean
