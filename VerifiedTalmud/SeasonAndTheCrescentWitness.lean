import VerifiedTalmud.Catalog
/-! 24a:2–3. Fix the direction relative to the sun and vary only the season. Assign the southern report to summer and the northern report to the rainy season as in the aligned explanation. -/
namespace Talmud.SeasonAndTheCrescentWitness
open Catalog

def paragraph2 : List String := ["כמה", "היה", "גבוה", "ולאין", "היה", "נוטה", "כו':", "תנא", "חדא", "לצפונה", "דבריו", "קיימין", "לדרומה", "לא", "אמר", "כלום", "והתניא", "איפכא", "לדרומה", "דבריו", "קיימין", "לצפונה", "לא", "אמר", "כלום"]
def paragraph3 : List String := ["לא", "קשיא", "כאן", "בימות", "החמה", "כאן", "בימות", "הגשמים"]

def words : List String := paragraph2 ++ paragraph3
abbrev testimony (summer north : Bool) := summer != north

theorem textualCase (n : Bool) :
    ((words.drop 9).take 7 = ["לצפונה", "דבריו", "קיימין", "לדרומה", "לא", "אמר", "כלום"] ∧
     (words.drop 18).take 7 = ["לדרומה", "דבריו", "קיימין", "לצפונה", "לא", "אמר", "כלום"]) ∧
    (testimony true n = !testimony false n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s n : Bool) :
    ((words.drop 27).take 6 = ["כאן", "בימות", "החמה", "כאן", "בימות", "הגשמים"]) ∧
    (testimony s n = true ↔ (s = true ∧ n = false) ∨ (s = false ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

end Talmud.SeasonAndTheCrescentWitness
