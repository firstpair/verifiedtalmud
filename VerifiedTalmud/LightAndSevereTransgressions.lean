import VerifiedTalmud.Catalog
/-! 12b:9–10. Kind 1 is a positive commandment, 2 a prohibition, 3 one punished by excision and 4 one punished by a court’s death penalty. Each of the two severities occurs unwittingly and intentionally. -/
namespace Talmud.LightAndSevereTransgressions
open Catalog

def paragraph9 : List String := ["היינו", "קלות", "היינו", "עשה", "ולא", "תעשה", "חמורות", "היינו", "כריתות", "ומיתות", "ב\"ד", "הודע", "היינו", "מזיד", "לא", "הודע", "היינו", "שוגג"]
def paragraph10 : List String := ["אמר", "רב", "יהודה", "ה\"ק", "על", "שאר", "עבירות", "שבתורה", "בין", "קלות", "בין", "חמורות", "בין", "שעשאן", "בשוגג", "בין", "שעשאן", "במזיד", "אותן", "שעשאן", "בשוגג", "בין", "נודע", "לו", "ספיקן", "בין", "לא", "נודע", "לו", "ספיקן", "ואלו", "הן", "קלות", "עשה", "ולא", "תעשה", "ואלו", "הן", "חמורות", "כריתות", "ומיתות", "ב\"ד"]

def words : List String := paragraph9 ++ paragraph10
abbrev light (kind : Nat) : Bool := decide (kind ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 20).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 4 = ["חמורות", "היינו", "כריתות", "ומיתות"]) ∧
    (light 1 = true ∧ light 2 = true ∧ light 3 = false ∧ light 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 30).take 6 = ["בין", "שעשאן", "בשוגג", "בין", "שעשאן", "במזיד"]) ∧
    (s = 2 → s + s = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LightAndSevereTransgressions
