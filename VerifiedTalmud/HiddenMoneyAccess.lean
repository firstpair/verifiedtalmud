import VerifiedTalmud.Catalog
/-! 30a:6–7. Apply the general ability-to-take criterion separately to the two locations. Hold the informant’s access fixed in the two settings. -/
namespace Talmud.HiddenMoneyAccess
open Catalog

def paragraph6 : List String := ["ת\"ר", "אמר", "להן", "אחד", "אני", "ראיתי", "אביכם", "שהטמין", "מעות", "בשידה", "תיבה", "ומגדל", "ואמר", "של", "פלוני", "הן", "של", "מעשר", "שני", "הן", "בבית", "לא", "אמר", "כלום", "בשדה", "דבריו", "קיימין"]
def paragraph7 : List String := ["כללו", "של", "דבר", "כל", "שבידו", "ליטלן", "דבריו", "קיימין", "אין", "בידו", "ליטלן", "לא", "אמר", "כלום"]

def words : List String := paragraph6 ++ paragraph7
abbrev accepted (_field access : Bool) := access

theorem textualCase (h f : Bool) :
    ((words.drop 20).take 7 = ["בבית", "לא", "אמר", "כלום", "בשדה", "דבריו", "קיימין"] ∧
     (words.drop 30).take 5 = ["כל", "שבידו", "ליטלן", "דבריו", "קיימין"]) ∧
    ((accepted false h = false ∧ accepted true f = true) ↔ h = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (a : Bool) :
    ((words.drop 35).take 6 = ["אין", "בידו", "ליטלן", "לא", "אמר", "כלום"]) ∧
    (accepted false a = accepted true a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HiddenMoneyAccess
