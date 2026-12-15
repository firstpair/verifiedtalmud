import VerifiedTalmud.Catalog
/-! 22b:2–5. Use the two opposite age requirements in the answer to the proposed broader reading. Use three stages and represent the onset of coloration separately from full maturity. -/
namespace Talmud.TheTwoBirdAgeWindows
open Catalog

def paragraph2 : List String := ["בני", "יונה", "קטנים", "ולא", "גדולים", "שיכול", "והלא", "דין", "הוא", "ומה", "תורים", "שלא", "הוכשרו", "בקטנים", "הוכשרו", "בגדולים", "בני", "יונה", "שהוכשרו", "בקטנים", "אינו", "דין", "שהוכשרו", "בגדולים", "תלמוד", "לומר", "בני", "יונה", "קטנים", "ולא", "גדולים"]
def paragraph3 : List String := ["מאי", "תלמודא", "אמר", "רבא", "לא", "לישתמיט", "קרא", "ולכתוב", "מן", "בני", "התורים", "או", "מן", "היונה"]
def paragraph4 : List String := ["אימא", "בני", "יונה", "דכתב", "בהו", "רחמנא", "בני", "קטנים", "אין", "גדולים", "לא", "תורים", "אי", "בעי", "גדולים", "לייתי", "אי", "בעי", "קטנים", "לייתי", "דומיא", "דבני", "יונה", "מה", "בני", "יונה", "קטנים", "אין", "גדולים", "לא", "אף", "תורים", "גדולים", "אין", "קטנים", "לא"]
def paragraph5 : List String := ["ת\"ר", "יכול", "יהו", "כל", "התורים", "וכל", "בני", "היונה", "כשרים", "תלמוד", "לומר", "מן", "התורים", "ולא", "כל", "התורים", "מן", "בני", "היונה", "ולא", "כל", "בני", "יונה", "פרט", "לתחילת", "הציהוב", "שבזה", "ושבזה", "שפסול", "מאימתי", "התורים", "כשרים", "משיזהיבו", "מאימתי", "בני", "יונה", "פסולין", "משיצהיבו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
inductive Stage where | young | changing | mature deriving DecidableEq
open Stage
abbrev fit (dove : Bool) (age : Stage) := age = (if dove then mature else young)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 34).take 1 = ["רבא"]) else
  false

theorem textualCase (a : Stage) :
    (inPassage «rava» = true ∧
     (words.drop 33).take 5 = ["אמר", "רבא", "לא", "לישתמיט", "קרא"] ∧
     (words.drop 68).take 13 = ["מה", "בני", "יונה", "קטנים", "אין", "גדולים", "לא", "אף", "תורים", "גדולים", "אין", "קטנים", "לא"]) ∧
    (¬ (fit true a ∧ fit false a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Stage) :
    (inPassage «rava» = true ∧
     (words.drop 104).take 6 = ["פרט", "לתחילת", "הציהוב", "שבזה", "ושבזה", "שפסול"]) ∧
    ((¬ fit true a ∧ ¬ fit false a) ↔ a = changing) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheTwoBirdAgeWindows
