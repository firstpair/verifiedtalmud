import VerifiedTalmud.Catalog
/-! 56b:5–6. The final reading accepts the turning of the heart while denying the act. Test whether that assignment is a counterexample to an implication from one to the other. Add the premise that Solomon fell short of David. The act flag denotes going after other gods in the closing explanation. -/
namespace Talmud.SolomonInclinationAction
open Catalog

def paragraph5 : List String := ["אמר", "ר'", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "כל", "האומר", "שלמה", "חטא", "אינו", "אלא", "טועה", "שנאמר", "(מלכים", "א", "יא,", "ד)", "ולא", "היה", "לבבו", "שלם", "עם", "ה'", "אלהיו", "כלבב", "דוד", "אביו", "כלבב", "דוד", "אביו", "הוא", "דלא", "הוה", "מיחטא", "נמי", "לא", "חטא"]
def paragraph6 : List String := ["אלא", "מה", "אני", "מקיים", "(מלכים", "א", "יא,", "ד)", "ויהי", "לעת", "זקנת", "שלמה", "נשיו", "הטו", "את", "לבבו", "ההיא", "כרבי", "נתן", "דר'", "נתן", "רמי", "כתיב", "ויהי", "לעת", "זקנת", "שלמה", "נשיו", "הטו", "את", "לבבו", "והכתיב", "כלבב", "דוד", "אביו", "כלבב", "דוד", "אביו", "הוא", "דלא", "הוה", "מיחטא", "נמי", "לא", "חטא", "הכי", "קאמר", "ויהי", "לעת", "זקנת", "שלמה", "נשיו", "הטו", "את", "לבבו", "ללכת", "אחרי", "אלהים", "אחרים", "ולא", "הלך"]

def words : List String := paragraph5 ++ paragraph6
abbrev reading (turned went : Bool) := turned = true ∧ went = false

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 9).take 1 = ["שלמה"]) else
  if p = «king-david» then decide ((words.drop 27).take 1 = ["דוד"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 2).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 57).take 1 = ["נתן"]) else
  false

theorem textualCase (t w : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «king-david» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 50).take 5 = ["שלמה", "נשיו", "הטו", "את", "לבבו"] ∧
     (words.drop 94).take 6 = ["ללכת", "אחרי", "אלהים", "אחרים", "ולא", "הלך"]) ∧
    (reading t w ↔ ¬ (t = true → w = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases w <;> decide

theorem consequence (t w matchesDavid : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «king-david» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 29).take 6 = ["כלבב", "דוד", "אביו", "הוא", "דלא", "הוה"] ∧
     (words.drop 35).take 4 = ["מיחטא", "נמי", "לא", "חטא"]) ∧
    (reading t w → matchesDavid = false → ¬ (matchesDavid = false ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases w <;> cases matchesDavid <;> decide

end Talmud.SolomonInclinationAction
