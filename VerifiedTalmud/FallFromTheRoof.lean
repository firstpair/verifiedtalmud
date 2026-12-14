import VerifiedTalmud.Catalog
/-! 66a:12–14. A true flag means he fell by his own act and a false flag that the wind pushed him. The speaker’s name is abbreviated in this text and is not modeled. The Gemara restores a missing clause so that the incident illustrates the rule. -/
namespace Talmud.FallFromTheRoof
open Catalog

def paragraph12 : List String := ["מעשה", "בבריא", "אחד", "שאמר", "כתבו", "גט", "לאשתי", "ועלה", "לראש", "הגג", "ונפל", "ומת", "אמר", "רשב\"ג", "אם", "מעצמו", "נפל", "הרי", "זה", "גט", "אם", "הרוח", "דחתו", "אינו", "גט:"]
def paragraph13 : List String := ["גמ׳", "מעשה", "לסתור"]
def paragraph14 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "אם", "הוכיח", "סופו", "על", "תחילתו", "הרי", "זה", "גט", "ומעשה", "נמי", "בבריא", "שאמר", "כתבו", "גט", "לאשתי", "ועלה", "לראש", "הגג", "ונפל", "ומת", "ואמר", "רשב\"ג", "אם", "מעצמו", "נפל", "הרי", "זה", "גט", "אם", "הרוח", "דחתו", "אינו", "גט"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev valid (fellByHimself : Bool) := fellByHimself

theorem textualCase (f : Bool) :
    ((words.drop 14).take 11 = ["אם", "מעצמו", "נפל", "הרי", "זה", "גט", "אם", "הרוח", "דחתו", "אינו", "גט:"]) ∧
    (valid f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 32).take 8 = ["אם", "הוכיח", "סופו", "על", "תחילתו", "הרי", "זה", "גט"]) ∧
    (valid a = valid b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FallFromTheRoof
