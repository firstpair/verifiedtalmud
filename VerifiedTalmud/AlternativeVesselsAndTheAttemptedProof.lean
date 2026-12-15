import VerifiedTalmud.Catalog
/-! 17b:7–10. Compare access to a loan with possession of other usable vessels. Identify the missing comparison for the attempted proof without inferring permission to use the vessels. -/
namespace Talmud.AlternativeVesselsAndTheAttemptedProof
open Catalog

def paragraph7 : List String := ["(תנן)", "המעשר", "פירותיו", "בשבת", "בשוגג", "יאכל", "במזיד", "לא", "יאכל", "לא", "צריכא", "דאית", "ליה", "פירי", "אחריני"]
def paragraph8 : List String := ["ת\"ש", "המטביל", "כליו", "בשבת", "בשוגג", "ישתמש", "בהן", "במזיד", "לא", "ישתמש", "בהן"]
def paragraph9 : List String := ["לא", "צריכא", "דאית", "ליה", "מאני", "אחריני", "א\"נ", "אפשר", "בשאלה"]
def paragraph10 : List String := ["ת\"ש", "המבשל", "בשבת", "בשוגג", "יאכל", "במזיד", "לא", "יאכל", "אסורא", "דשבת", "שאני:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev alternative (own borrow : Bool) := own || borrow
abbrev forcedUse (deliberate own borrow : Bool) := deliberate && !alternative own borrow

theorem textualCase (o : Bool) :
    ((words.drop 28).take 7 = ["דאית", "ליה", "מאני", "אחריני", "א\"נ", "אפשר", "בשאלה"]) ∧
    (alternative o true ≠ alternative o false ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d o b : Bool) :
    ((words.drop 22).take 4 = ["במזיד", "לא", "ישתמש", "בהן"] ∧
     (words.drop 28).take 7 = ["דאית", "ליה", "מאני", "אחריני", "א\"נ", "אפשר", "בשאלה"]) ∧
    (forcedUse d o b = true ↔ d = true ∧ o = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> cases b <;> decide

end Talmud.AlternativeVesselsAndTheAttemptedProof
