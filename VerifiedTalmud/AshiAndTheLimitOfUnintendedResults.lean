import VerifiedTalmud.Catalog
/-! 33b:10–11. The eating purpose supplies lack of intent for the secondary result. Under the qualification raised by Abaye and Rava, availability of this argument still depends on whether that result is inevitable. Compare lack of intent alone with the narrower argument after the objection. Precisely an unintended yet inevitable result distinguishes them. -/
namespace Talmud.AshiAndTheLimitOfUnintendedResults
open Catalog

def paragraph10 : List String := ["אמר", "רב", "אשי", "כגון", "שלקטן", "לאכילה", "ור'", "אליעזר", "בר'", "שמעון", "סבר", "לה", "כאבוה", "דאמר", "דבר", "שאין", "מתכוין", "מותר"]
def paragraph11 : List String := ["והא", "אביי", "ורבא", "דאמרי", "תרוייהו", "מודה", "ר\"ש", "בפסיק", "רישיה", "ולא", "ימות"]

def words : List String := paragraph10 ++ paragraph11
def appeal (intended inevitable : Bool) := !intended && !inevitable

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «abaye» then decide ((words.drop 19).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["ורבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 3 = ["כגון", "שלקטן", "לאכילה"] ∧
     (words.drop 14).take 4 = ["דבר", "שאין", "מתכוין", "מותר"] ∧
     (words.drop 23).take 2 = ["מודה", "ר\"ש"]) ∧
    (appeal false i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a i : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 3 = ["סבר", "לה", "כאבוה"] ∧
     (words.drop 18).take 5 = ["והא", "אביי", "ורבא", "דאמרי", "תרוייהו"] ∧
     (words.drop 25).take 4 = ["בפסיק", "רישיה", "ולא", "ימות"]) ∧
    ((!a) ≠ appeal a i ↔ a = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> decide

end Talmud.AshiAndTheLimitOfUnintendedResults
