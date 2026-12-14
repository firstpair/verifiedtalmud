import VerifiedTalmud.Catalog
/-! 50a:12–14. Rabbi Eliezer Nayota’a teaches that orphans pay only from inferior land (grade 0; 1 is intermediate, 2 superior). The first flag is payment from orphans; the second that the damaged land was strips of superior land. Rabbi Eliezer Nayota’a has no catalog entry. One who damaged inferior land pays from superior land; one who damaged strips of superior land pays from intermediate land. -/
namespace Talmud.OrphansPayFromInferiorLand
open Catalog

def paragraph12 : List String := ["איני", "והתני", "רבי", "אליעזר", "ניותאה", "אין", "נפרעין", "מנכסי", "יתומים", "אלא", "מן", "הזיבורית", "ואפילו", "הן", "עידית", "מאי", "אפילו", "הן", "עידית", "לאו", "אע\"ג", "דכתיב", "עידית", "בשטרא"]
def paragraph13 : List String := ["לא", "מאי", "עידית", "שפאי", "עידית", "כדרבא"]
def paragraph14 : List String := ["דאמר", "רבא", "הזיק", "זיבורית", "גובה", "מן", "העידית", "שפאי", "עידית", "גובה", "מן", "הבינונית", "וגבי", "יתמי", "אוקמוה", "רבנן", "אדאורייתא:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev grade (orphans stripsDamaged : Bool) : Nat := if orphans then 0 else if stripsDamaged then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 30).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 7 = ["אין", "נפרעין", "מנכסי", "יתומים", "אלא", "מן", "הזיבורית"]) ∧
    (grade true s = 0) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 32).take 10 = ["הזיק", "זיבורית", "גובה", "מן", "העידית", "שפאי", "עידית", "גובה", "מן", "הבינונית"]) ∧
    (grade false true = 1 ∧ grade false false = 2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OrphansPayFromInferiorLand
