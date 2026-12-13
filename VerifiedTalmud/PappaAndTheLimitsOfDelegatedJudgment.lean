import VerifiedTalmud.Catalog
/-! 84b:8–9. Compare the proposed frequency test with the final test requiring financial loss as well. A frequent claim without such loss is the unique disagreement, as in the humiliation example. When a case and its opposite on both criteria are both excluded, each must meet exactly one condition. This locates the two examples and explains why the sum collected by Rav Pappa is not itself decisive. -/
namespace Talmud.PappaAndTheLimitsOfDelegatedJudgment
open Catalog

def paragraph8 : List String := ["הרי", "בושת", "ופגם", "דשכיח", "נעביד", "שליחותייהו", "אמרי", "הכי", "נמי", "דהא", "רב", "פפא", "אגבי", "ארבע", "מאה", "זוזי", "לבושת", "והא", "ליתיה", "לדרב", "פפא", "דשלח", "ליה", "רב", "חסדא", "לרב", "נחמן", "ושלח", "ליה", "חסדא", "חסדא", "קנסא", "קא", "מגבית", "בבבל"]
def paragraph9 : List String := ["אלא", "כי", "עבדינן", "שליחותייהו", "במילתא", "דשכיחא", "ואית", "ביה", "חסרון", "כיס", "אבל", "מילתא", "דשכיחא", "ולית", "ביה", "חסרון", "כיס", "אי", "נמי", "מילתא", "דלא", "שכיחא", "ואית", "ביה", "חסרון", "כיס", "לא", "עבדינן", "שליחותייהו", "הלכך", "אדם", "באדם", "אע\"ג", "דאית", "ביה", "חסרון", "כיס", "כיון", "דלא", "שכיחא", "לא", "עבדינן", "שליחותייהו", "בושת", "אע\"ג", "דשכיחא", "כיון", "דלית", "ביה", "חסרון", "כיס", "לא", "עבדינן", "שליחותייהו"]

def words : List String := paragraph8 ++ paragraph9
def hear (common loss : Bool) := common && loss

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 2 = ["רב", "פפא"]) else
  if p = «rav-chisda» then decide ((words.drop 23).take 2 = ["רב", "חסדא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 25).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (c l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 39).take 6 = ["במילתא", "דשכיחא", "ואית", "ביה", "חסרון", "כיס"] ∧
     (words.drop 78).take 11 = ["בושת", "אע\"ג", "דשכיחא", "כיון", "דלית", "ביה", "חסרון", "כיס", "לא", "עבדינן", "שליחותייהו"]) ∧
    (hear c l ≠ c ↔ c = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

theorem consequence (c l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 65).take 13 = ["אדם", "באדם", "אע\"ג", "דאית", "ביה", "חסרון", "כיס", "כיון", "דלא", "שכיחא", "לא", "עבדינן", "שליחותייהו"] ∧
     (words.drop 10).take 7 = ["רב", "פפא", "אגבי", "ארבע", "מאה", "זוזי", "לבושת"]) ∧
    ((hear c l = false ∧ hear (!c) (!l) = false) ↔ c ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

end Talmud.PappaAndTheLimitsOfDelegatedJudgment
