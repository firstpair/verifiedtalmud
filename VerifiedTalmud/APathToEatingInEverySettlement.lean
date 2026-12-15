import VerifiedTalmud.Catalog
/-! 36b:2–4. Track potential permission after redemption separately from present permission in every settlement. Fix both as initially restricted and use the possibility of redemption cited for impure second tithe. -/
namespace Talmud.APathToEatingInEverySettlement
open Catalog

def paragraph2 : List String := ["דתניא", "יכול", "יצא", "אדם", "ידי", "חובתו", "בביכורים", "ת\"ל", "(שמות", "יב,", "כ)", "בכל", "מושבותיכם", "תאכלו", "מצות", "מצה", "הנאכלת", "בכל", "מושבות", "יצאו", "ביכורים", "שאינן", "נאכלין", "בכל", "מושבות", "אלא", "בירושלים", "יכול", "שאני", "מוציא", "אף", "מעשר", "שני", "תלמוד", "לומר", "מצות", "מצות", "ריבה"]
def paragraph3 : List String := ["ומה", "ראית", "לרבות", "מעשר", "שני", "ולהוציא", "ביכורים", "מרבה", "אני", "מעשר", "שני", "שיש", "לו", "היתר", "בכל", "מושבות", "כדר'", "(אליעזר)", "ומוציא", "אני", "ביכורים", "שאין", "להן", "היתר", "בכל", "מושבות"]
def paragraph4 : List String := ["דא\"ר", "(אליעזר)", "מנין", "למעשר", "שני", "שנטמא", "שפודין", "אותו", "אפי'", "בירושלים", "ת\"ל", "(דברים", "יד,", "כד)", "כי", "לא", "תוכל", "שאתו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev qualifies (currentlyEverywhere canRedeem : Bool) := currentlyEverywhere || canRedeem

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 55).take 1 = ["(אליעזר)"]) else
  false

theorem textualCase (c r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 8 = ["יצאו", "ביכורים", "שאינן", "נאכלין", "בכל", "מושבות", "אלא", "בירושלים"] ∧
     (words.drop 45).take 9 = ["מרבה", "אני", "מעשר", "שני", "שיש", "לו", "היתר", "בכל", "מושבות"]) ∧
    (qualifies c r ≠ c ↔ c = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 56).take 8 = ["ומוציא", "אני", "ביכורים", "שאין", "להן", "היתר", "בכל", "מושבות"] ∧
     (words.drop 66).take 8 = ["מנין", "למעשר", "שני", "שנטמא", "שפודין", "אותו", "אפי'", "בירושלים"]) ∧
    (qualifies false true = true ∧ qualifies false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.APathToEatingInEverySettlement
