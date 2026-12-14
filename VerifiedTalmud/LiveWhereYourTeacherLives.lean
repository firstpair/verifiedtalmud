import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8a:22–24. One should live where his teacher lives: while Shimei ben Gera, Solomon’s teacher, was alive, Solomon did not marry Pharaoh’s daughter. The speaker is linked to rav-hiyya-b-ami, the catalog’s entry for this student of Ulla, whose title the Hebrew gives as Rabbi. Flags: near the teacher, and submitting to him. The teaching holds for a student who submits to his teacher; one who does not should not live in his place. -/
namespace Talmud.LiveWhereYourTeacherLives
open Catalog

def paragraph22 : List String := ["ואמר", "רבי", "חייא", "בר", "אמי", "משמיה", "דעולא", "לעולם", "ידור", "אדם", "במקום", "רבו", "שכל", "זמן", "ששמעי", "בן", "גרא", "קיים", "לא", "נשא", "שלמה", "את", "בת", "פרעה"]
def paragraph23 : List String := ["והתניא", "אל", "ידור"]
def paragraph24 : List String := ["לא", "קשיא", "הא", "דכייף", "ליה", "הא", "דלא", "כייף", "ליה:"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev shouldLiveThere (nearTeacher submits : Bool) := !nearTeacher || submits

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-ami» then decide ((words.drop 1).take 4 = ["רבי", "חייא", "בר", "אמי"]) else
  if p = «ulla» then decide ((words.drop 5).take 2 = ["משמיה", "דעולא"]) else
  if p = «shimei» then decide ((words.drop 14).take 3 = ["ששמעי", "בן", "גרא"]) else
  if p = «king-solomon» then decide ((words.drop 20).take 1 = ["שלמה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-hiyya-b-ami» = true ∧
     inPassage «ulla» = true ∧
     inPassage «shimei» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 7).take 17 = ["לעולם", "ידור", "אדם", "במקום", "רבו", "שכל", "זמן", "ששמעי", "בן", "גרא", "קיים", "לא", "נשא", "שלמה", "את", "בת", "פרעה"]) ∧
    (shouldLiveThere n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-hiyya-b-ami» = true ∧
     inPassage «ulla» = true ∧
     inPassage «shimei» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 27).take 8 = ["לא", "קשיא", "הא", "דכייף", "ליה", "הא", "דלא", "כייף"]) ∧
    (shouldLiveThere true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LiveWhereYourTeacherLives
