import VerifiedTalmud.Catalog
/-! 29a:6–7. Model the mishna’s general categories, holding all other qualifications fixed. The listed exceptions concern prohibitions. The listed flag selects one of the three named exceptions. Assume priestly status where required. -/
namespace Talmud.TimeAndTheThreeListedExceptions
open Catalog

def paragraph6 : List String := ["מתני׳", "כל", "מצות", "הבן", "על", "האב", "אנשים", "חייבין", "ונשים", "פטורות", "וכל", "מצות", "האב", "על", "הבן", "אחד", "אנשים", "ואחד", "נשים", "חייבין", "וכל", "מצות", "עשה", "שהזמן", "גרמא", "אנשים", "חייבין", "ונשים", "פטורות", "וכל", "מצות", "עשה", "שלא", "הזמן", "גרמא", "אחד", "האנשים", "ואחד", "הנשים", "חייבין"]
def paragraph7 : List String := ["וכל", "מצות", "לא", "תעשה", "בין", "שהזמן", "גרמא", "בין", "שלא", "הזמן", "גרמא", "אחד", "האנשים", "ואחד", "הנשים", "חייבין", "חוץ", "מבל", "תקיף", "ובל", "תשחית", "ובל", "תטמא", "למתים:"]

def words : List String := paragraph6 ++ paragraph7
abbrev generalRule (male positive timed listed : Bool) := male || !(if positive then timed else listed)

theorem textualCase (m : Bool) :
    ((words.drop 20).take 9 = ["וכל", "מצות", "עשה", "שהזמן", "גרמא", "אנשים", "חייבין", "ונשים", "פטורות"] ∧
     (words.drop 29).take 11 = ["וכל", "מצות", "עשה", "שלא", "הזמן", "גרמא", "אחד", "האנשים", "ואחד", "הנשים", "חייבין"]) ∧
    (generalRule m true true false ≠ generalRule m true false false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t l : Bool) :
    ((words.drop 40).take 11 = ["וכל", "מצות", "לא", "תעשה", "בין", "שהזמן", "גרמא", "בין", "שלא", "הזמן", "גרמא"] ∧
     (words.drop 56).take 8 = ["חוץ", "מבל", "תקיף", "ובל", "תשחית", "ובל", "תטמא", "למתים:"]) ∧
    (generalRule true false t l ≠ generalRule false false t l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

end Talmud.TimeAndTheThreeListedExceptions
