import VerifiedTalmud.Catalog
/-! 19a:21–24. The first flag marks tefillin of the arm and the second that they are worn under the garments. Rabbi Ami ruled that tefillin interpose; the later answer limits that to the arm tefillin. One baraita says tefillin interpose and another that they do not: the first speaks of the arm tefillin, the second of the head tefillin. -/
namespace Talmud.ArmTefillinInterpose
open Catalog

def paragraph21 : List String := ["איגלגל", "מילתא", "ומטא", "לקמיה", "דרבי", "אמי", "א\"ל", "תלמוד", "ערוך", "הוא", "בידינו", "תפילין", "חוצצות"]
def paragraph22 : List String := ["מיתיבי", "כהנים", "בעבודתן", "ולוים", "בדוכנן", "וישראל", "במעמדן", "פטורין", "מן", "התפלה", "ומן", "התפילין", "מאי", "לאו", "אם", "הניחן", "אינן", "חוצצות", "לא", "אם", "הניחן", "חוצצות"]
def paragraph23 : List String := ["א\"ה", "פטורים", "אסורים", "מיבעי", "ליה", "כיון", "דאיכא", "לוים", "וישראל", "דלא", "מתנו", "ליה", "אסור", "משום", "הכי", "תנא", "פטורין"]
def paragraph24 : List String := ["והתניא", "אם", "הניחן", "אינן", "חוצצות", "לא", "קשיא", "הא", "דיד", "הא", "דראש"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev interposes (onArm worn : Bool) := worn && onArm

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 4).take 2 = ["דרבי", "אמי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 7).take 6 = ["תלמוד", "ערוך", "הוא", "בידינו", "תפילין", "חוצצות"]) ∧
    (interposes true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 57).take 6 = ["לא", "קשיא", "הא", "דיד", "הא", "דראש"]) ∧
    (interposes false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ArmTefillinInterpose
