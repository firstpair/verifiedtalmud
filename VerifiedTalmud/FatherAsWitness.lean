import VerifiedTalmud.Catalog
/-! 3a:4–5. The flags record acceptance and fulfillment. The flag records that the witness is the father of the party. Heaven and earth are then called as witnesses. -/
namespace Talmud.FatherAsWitness
open Catalog

def paragraph4 : List String := ["אלא", "כך", "אומרים", "העובדי", "כוכבים", "לפני", "הקב\"ה", "רבש\"ע", "ישראל", "שקיבלוה", "היכן", "קיימוה"]
def paragraph5 : List String := ["אמר", "להם", "הקב\"ה", "אני", "מעיד", "בהם", "שקיימו", "את", "התורה", "כולה", "אומרים", "לפניו", "רבש\"ע", "כלום", "יש", "אב", "שמעיד", "על", "בנו", "דכתיב", "(שמות", "ד,", "כב)", "בני", "בכורי", "ישראל", "אמר", "להם", "הקב\"ה", "שמים", "וארץ", "יעידו", "בהם", "שקיימו", "את", "התורה", "כולה"]

def words : List String := paragraph4 ++ paragraph5
abbrev credited (accepted kept : Bool) := accepted && kept
abbrev admissible (isFather : Bool) := !isFather

theorem textualCase (k : Bool) :
    ((words.drop 8).take 4 = ["ישראל", "שקיבלוה", "היכן", "קיימוה"]) ∧
    (credited true k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (f : Bool) :
    ((words.drop 25).take 6 = ["כלום", "יש", "אב", "שמעיד", "על", "בנו"]) ∧
    (admissible f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FatherAsWitness
