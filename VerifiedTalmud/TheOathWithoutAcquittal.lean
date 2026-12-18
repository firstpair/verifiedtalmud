import VerifiedTalmud.Catalog
/-! 39a:14–15. The flags say whether the sin carries karet, court execution, or is a vain oath. Other sins are cleared; this one is not. -/
namespace Talmud.TheOathWithoutAcquittal
open Catalog

def paragraph14 : List String := ["ואלא", "משום", "דחמירא", "ומי", "חמירא", "והתנן", "אלו", "הן", "קלות", "עשה", "ולא", "תעשה", "חוץ", "מלא", "תשא", "חמורות", "זו", "כריתות", "ומיתות", "ב\"ד", "ולא", "תשא", "עמהן"]
def paragraph15 : List String := ["אלא", "כדקתני", "טעמא", "וכל", "עבירות", "שבתורה", "נאמר", "בהן", "ונקה", "וכאן", "נאמר", "לא", "ינקה"]

def words : List String := paragraph14 ++ paragraph15
abbrev severe2227 (karet courtDeath vainOath : Bool) := karet || courtDeath || vainOath
abbrev cleared2227 (vainOath : Bool) := !vainOath

theorem textualCase (k c v : Bool) :
    ((words.drop 15).take 8 = ["חמורות", "זו", "כריתות", "ומיתות", "ב\"ד", "ולא", "תשא", "עמהן"]) ∧
    (severe2227 k c v = true ↔ k = true ∨ c = true ∨ v = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases c <;> cases v <;> decide

theorem consequence  :
    ((words.drop 26).take 10 = ["וכל", "עבירות", "שבתורה", "נאמר", "בהן", "ונקה", "וכאן", "נאמר", "לא", "ינקה"]) ∧
    (cleared2227 true = false ∧ cleared2227 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOathWithoutAcquittal
