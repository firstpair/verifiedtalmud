import VerifiedTalmud.Catalog
/-! 72b:11–12. The flag records that a market price has been published. Take the figures as measures per unit of money for new and old grain. The baraita requires a published price for both. -/
namespace Talmud.MarketPriceBeforeContract
open Catalog

def paragraph11 : List String := ["ולמאן", "דסליק", "אדעתין", "מעיקרא", "דאמר", "ר'", "יוחנן", "אפי'", "כדורמוס", "הזה", "אלא", "מתני'", "דקתני", "אין", "פוסקין", "על", "הפירות", "עד", "שיצא", "השער", "יצא", "השער", "פוסקין", "היכי", "משכחת", "לה", "מתניתין", "בחיטי", "דאכלבי", "וארבי", "דמשוך", "תרעיה", "טפי"]
def paragraph12 : List String := ["ת\"ר", "אין", "פוסקין", "על", "הפירות", "עד", "שיצא", "השער", "יצא", "השער", "פוסקין", "אע\"פ", "שאין", "לזה", "יש", "לזה", "היו", "חדשות", "מארבע", "וישנות", "משלש", "אין", "פוסקין", "עד", "שיצא", "השער", "לחדש", "ולישן"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayFix (priced : Bool) := priced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 10 = ["אין", "פוסקין", "על", "הפירות", "עד", "שיצא", "השער", "יצא", "השער", "פוסקין"]) ∧
    (mayFix p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n o : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 49).take 5 = ["היו", "חדשות", "מארבע", "וישנות", "משלש"]) ∧
    (n = 4 → o = 3 → n - o = 1 ∧ o < n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MarketPriceBeforeContract
