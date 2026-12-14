import VerifiedTalmud.Catalog
/-! 88a:11–12. Moses made one for the anointing oil. On the Rabbis’ view, since it existed it remained, even with no later need. Rabbi Shimon holds it was made for the moment and then hidden away, so only a continuing need would keep it. Rabbi Shimon of the Mishnah is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.HinOfMoses
open Catalog

def paragraph11 : List String := ["אמר", "מר", "רבי", "שמעון", "אומר", "לא", "היה", "שם", "הין", "שפיר", "קאמר", "להו", "רבי", "שמעון", "לרבנן", "ורבנן", "הוה", "הין", "דעבד", "משה", "לשמן", "המשחה", "דכתיב", "(שמות", "ל,", "כד)", "ושמן", "זית", "הין"]
def paragraph12 : List String := ["מר", "סבר", "כיון", "דלדורות", "לא", "הוה", "צריך", "לפי", "שעה", "הוא", "דעבדיה", "ואיגנז", "ואידך", "כיון", "דהוה", "הוה"]

def words : List String := paragraph11 ++ paragraph12
abbrev hinKept (madeByMoses neededLater followsShimon : Bool) := madeByMoses && (neededLater || !followsShimon)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 7 = ["רבי", "שמעון", "אומר", "לא", "היה", "שם", "הין"]) else
  if p = «moses» then decide ((words.drop 18).take 2 = ["דעבד", "משה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «moses» = true ∧
     (words.drop 17).take 5 = ["הין", "דעבד", "משה", "לשמן", "המשחה"]) ∧
    (hinKept m false false = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (n : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «moses» = true ∧
     (words.drop 31).take 10 = ["כיון", "דלדורות", "לא", "הוה", "צריך", "לפי", "שעה", "הוא", "דעבדיה", "ואיגנז"]) ∧
    (hinKept true n true = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.HinOfMoses
