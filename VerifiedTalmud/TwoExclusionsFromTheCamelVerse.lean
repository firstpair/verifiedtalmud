import VerifiedTalmud.Catalog
/-! 60a:5–6. Track exclusion from the dietary inference alone. The first reading singles out milk, leaving the question about blood unresolved. The second derivation extends the exclusion to blood. The question here concerns the underlying classification independently of restrictions on particular acts. -/
namespace Talmud.TwoExclusionsFromTheCamelVerse
open Catalog

def paragraph5 : List String := ["אמר", "מר", "מכאן", "ואילך", "כיונק", "שקץ", "ורמינהי", "יכול", "יהא", "חלב", "מהלכי", "שתים", "טמא", "ודין", "הוא", "ומה", "בהמה", "שהקלת", "במגעה", "החמרת", "בחלבה", "אדם", "שהחמרת", "במגעו", "אינו", "דין", "שתחמיר", "בחלבו"]
def paragraph6 : List String := ["תלמוד", "לומר", "(ויקרא", "יא,", "ד)", "את", "הגמל", "כי", "מעלה", "גרה", "הוא", "הוא", "טמא", "ואין", "חלב", "מהלכי", "שתים", "טמא", "אלא", "טהור", "יכול", "אוציא", "את", "החלב", "שאינו", "שוה", "בכל", "ולא", "אוציא", "את", "הדם", "שהוא", "שוה", "בכל", "תלמוד", "לומר", "הוא", "הוא", "טמא", "ואין", "דם", "מהלכי", "שתים", "טמא", "אלא", "טהור"]

def words : List String := paragraph5 ++ paragraph6
inductive Product where | milk | blood deriving DecidableEq
open Product
abbrev excluded (second : Bool) (p : Product) := p = milk ∨ second = true

theorem textualCase  :
    ((words.drop 39).take 9 = ["הוא", "טמא", "ואין", "חלב", "מהלכי", "שתים", "טמא", "אלא", "טהור"] ∧
     (words.drop 48).take 11 = ["יכול", "אוציא", "את", "החלב", "שאינו", "שוה", "בכל", "ולא", "אוציא", "את", "הדם"]) ∧
    (excluded false milk ∧ ¬ excluded false blood) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Product) :
    ((words.drop 64).take 10 = ["הוא", "הוא", "טמא", "ואין", "דם", "מהלכי", "שתים", "טמא", "אלא", "טהור"]) ∧
    ((excluded true p ∧ ¬ excluded false p) ↔ p = blood) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoExclusionsFromTheCamelVerse
