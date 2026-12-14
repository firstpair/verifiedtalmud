import VerifiedTalmud.Catalog
/-! 95b:16–18. The flags mark the owner working for the borrower when the animal was borrowed and when it died. Read alone, liability needs his absence at both times. Presence at the borrowing suffices for exemption; presence at the death without presence at the borrowing does not. -/
namespace Talmud.OwnerPresentAtTheBorrowing
open Catalog

def paragraph16 : List String := ["אביי", "סבר", "לה", "כר'", "יאשיה", "ומתרץ", "לקראי", "כר'", "יאשיה", "בעליו", "אין", "עמו", "שלם", "ישלם", "טעמא", "דליתיה", "בתרוייהו", "הא", "איתיה", "בחדא", "וליתיה", "בחדא", "פטור"]
def paragraph17 : List String := ["והא", "כתיב", "אם", "בעליו", "עמו", "לא", "ישלם", "טעמא", "דאיתיה", "בתרוייהו", "הא", "אי", "איתיה", "בחדא", "וליתיה", "בחדא", "מחייב"]
def paragraph18 : List String := ["לומר", "לך", "היה", "עמו", "בשעת", "שאילה", "אינו", "צריך", "להיות", "עמו", "בשעת", "שבורה", "ומתה", "היה", "עמו", "בשעת", "שבורה", "ומתה", "צריך", "להיות", "עמו", "בשעת", "שאילה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev borrowerExempt (ownerAtBorrowing ownerAtDeath : Bool) := ownerAtBorrowing || (ownerAtDeath && ownerAtBorrowing)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 4).take 1 = ["יאשיה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 14).take 3 = ["טעמא", "דליתיה", "בתרוייהו"]) ∧
    (borrowerExempt false false = false ∧ borrowerExempt true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 53).take 10 = ["היה", "עמו", "בשעת", "שבורה", "ומתה", "צריך", "להיות", "עמו", "בשעת", "שאילה"]) ∧
    (borrowerExempt false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OwnerPresentAtTheBorrowing
