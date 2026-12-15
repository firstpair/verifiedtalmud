import VerifiedTalmud.Catalog
/-! 33b:9–10. Married woman always; brother’s wife if the men are brothers; wife’s sister if the women are sisters; menstruant if they were. At most four. Three months, in case they conceived; minors who cannot conceive go back immediately. -/
namespace Talmud.SwitchedBridesUnderTheCanopy
open Catalog

def paragraph9 : List String := ["מתני׳", "שנים", "שקידשו", "שתי", "נשים", "ובשעת", "כניסתן", "לחופה", "החליפו", "את", "של", "זה", "לזה", "ואת", "של", "זה", "לזה", "הרי", "אלו", "חייבין", "משום", "אשת", "איש", "ואם", "היו", "אחין", "משום", "אשת", "אח", "ואם", "היו", "אחיות", "משום", "אשה", "אל", "אחותה", "ואם", "היו", "נדות", "משום", "נדה"]
def paragraph10 : List String := ["ומפרישין", "אותן", "שלשה", "חדשים", "שמא", "מעוברות", "הן", "ואם", "היו", "קטנות", "שאינן", "ראויות", "לילד", "מחזירים", "אותן", "מיד", "ואם", "היו", "כהנות", "נפסלו", "מן", "התרומה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev offenses (brothers sisters menstruating : Bool) : Nat := 1 + (if brothers then 1 else 0) + (if sisters then 1 else 0) + (if menstruating then 1 else 0)
abbrev separationMonths (minors : Bool) : Nat := if minors then 0 else 3

theorem textualCase  :
    ((words.drop 23).take 13 = ["ואם", "היו", "אחין", "משום", "אשת", "אח", "ואם", "היו", "אחיות", "משום", "אשה", "אל", "אחותה"]) ∧
    (offenses false false false = 1 ∧ offenses true true true = 4 ∧ offenses true false true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 7 = ["ומפרישין", "אותן", "שלשה", "חדשים", "שמא", "מעוברות", "הן"]) ∧
    (separationMonths false = 3 ∧ separationMonths true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SwitchedBridesUnderTheCanopy
