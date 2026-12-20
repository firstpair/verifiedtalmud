import VerifiedTalmud.Catalog
/-! 62b:7, 62b:9. In the objection assume the pictured person would weaken without it if it were his only food. A vow restricted to one item need not be harmless. Distinguish the need to compel someone from whether a harmful undertaking takes effect at all. Model the discretion condition stated here, excluding harm to another person. -/
namespace Talmud.TheLastGrapeSeed
open Catalog

def paragraph7 : List String := ["וגבי", "נדרים", "מי", "לא", "עסקינן", "דליכא", "אלא", "האי", "חרצן", "דאי", "לא", "אכיל", "ליה", "חליש"]
def paragraph9 : List String := ["מ\"ט", "דאמר", "קרא", "(ויקרא", "ה,", "ד)", "להרע", "או", "להיטיב", "מה", "הטבה", "רשות", "אף", "הרעה", "רשות", "יצא", "להרע", "לאחרים", "שאין", "הרשות", "בידו:"]
def context62bp6 : List String := ["אלא", "אמר", "רבא", "כגון", "שהיה", "חרצן", "מונח", "לפניו", "גבי", "נדרים", "בהאי", "הוא", "דמיתסר", "לא", "מצי", "כפי", "ליה", "גבי", "נזיר", "דאיתסר", "נמי", "באחריני", "מצי", "כפי", "ליה"]
def context62bp8 : List String := ["אלא", "אמר", "אביי", "למה", "רבו", "צריך", "לכפותו", "לנזירות", "ואין", "צריך", "לכפותו", "לנדרים", "ואינו", "צריך", "לכפותו", "לשבועה"]
def words : List String := paragraph7 ++ paragraph9

def weakens (onlyFood barred : Bool) := onlyFood && barred
def discretionary (harmsAnother : Bool) := !harmsAnother

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context62bp6.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «abaye» then decide ((context62bp8.drop 0).take 3 = ["אלא", "אמר", "אביי"]) else
  false

theorem scarcity (onlyFood : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 9 = ["דליכא", "אלא", "האי", "חרצן", "דאי", "לא", "אכיל", "ליה", "חליש"]) ∧
    (weakens onlyFood true ≠ weakens onlyFood false ↔ onlyFood = true) := by
  refine ⟨by decide, ?_⟩
  cases onlyFood <;> decide

theorem authority (sworn h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 23).take 6 = ["מה", "הטבה", "רשות", "אף", "הרעה", "רשות"] ∧
     (words.drop 29).take 6 = ["יצא", "להרע", "לאחרים", "שאין", "הרשות", "בידו:"]) ∧
    ((sworn && discretionary h) ≠ sworn ↔ sworn = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases sworn <;> cases h <;> decide

end Talmud.TheLastGrapeSeed
