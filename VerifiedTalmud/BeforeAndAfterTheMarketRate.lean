import VerifiedTalmud.Catalog
/-! 72b:6–7. Take availability elsewhere as given once the public market rate exists. Ready denotes one of the stated stages. Specialize readiness to the kiln milestone and assume no other basis for advance pricing. -/
namespace Talmud.BeforeAndAfterTheMarketRate
open Catalog

def paragraph6 : List String := ["מתני׳", "אין", "פוסקין", "על", "הפירות", "עד", "שיצא", "השער", "יצא", "השער", "פוסקין", "ואע\"פ", "שאין", "לזה", "יש", "לזה"]
def paragraph7 : List String := ["היה", "הוא", "תחילה", "לקוצרים", "פוסק", "עמו", "על", "הגדיש", "ועל", "העביט", "של", "ענבים", "ועל", "המעטן", "של", "זיתים", "ועל", "הביצים", "של", "יוצר", "ועל", "הסיד", "מששקעו", "בכבשן"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayFix (rate ready : Bool) := rate || ready

theorem textualCase (r : Bool) :
    ((words.drop 8).take 8 = ["יצא", "השער", "פוסקין", "ואע\"פ", "שאין", "לזה", "יש", "לזה"] ∧
     (words.drop 16).take 8 = ["היה", "הוא", "תחילה", "לקוצרים", "פוסק", "עמו", "על", "הגדיש"]) ∧
    (mayFix r true ≠ mayFix r false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r k : Bool) :
    ((words.drop 1).take 7 = ["אין", "פוסקין", "על", "הפירות", "עד", "שיצא", "השער"] ∧
     (words.drop 36).take 4 = ["ועל", "הסיד", "מששקעו", "בכבשן"]) ∧
    (mayFix r k = false ↔ r = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases k <;> decide

end Talmud.BeforeAndAfterTheMarketRate
