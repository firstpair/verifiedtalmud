import VerifiedTalmud.Catalog
/-! 30a:8–9. The father is heard directly. A genuine communication establishes the designation while a stratagem does not. The amount and place can both match. Even then the dream supplies no legal evidence for the designation. -/
namespace Talmud.HiddenCoinsAndTheDreamReport
open Catalog

def paragraph8 : List String := ["הרי", "שראו", "את", "אביהן", "שהטמין", "מעות", "בשידה", "תיבה", "ומגדל", "ואמר", "של", "פלוני", "הן", "של", "מעשר", "שני", "הן", "אם", "כמוסר", "דבריו", "קיימין", "אם", "כמערים", "לא", "אמר", "כלום"]
def paragraph9 : List String := ["הרי", "שהיה", "מצטער", "על", "מעות", "שהניח", "לו", "אביו", "ובא", "בעל", "החלום", "ואמר", "לו", "כך", "וכך", "הן", "במקום", "פלוני", "הן", "של", "מעשר", "שני", "הן", "זה", "היה", "מעשה", "ואמרו", "דברי", "חלומות", "לא", "מעלין", "ולא", "מורידין:"]

def words : List String := paragraph8 ++ paragraph9
abbrev establishes134 (father sincere _amount _place : Bool) := father && sincere

theorem textualCase (s a p : Bool) :
    ((words.drop 17).take 9 = ["אם", "כמוסר", "דבריו", "קיימין", "אם", "כמערים", "לא", "אמר", "כלום"]) ∧
    (establishes134 true s a p = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> cases p <;> decide

theorem consequence (s a p : Bool) :
    ((words.drop 39).take 10 = ["כך", "וכך", "הן", "במקום", "פלוני", "הן", "של", "מעשר", "שני", "הן"] ∧
     (words.drop 53).take 6 = ["דברי", "חלומות", "לא", "מעלין", "ולא", "מורידין:"]) ∧
    (establishes134 false s true true = false ∧ establishes134 false s a p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> cases p <;> decide

end Talmud.HiddenCoinsAndTheDreamReport
