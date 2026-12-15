import VerifiedTalmud.Catalog
/-! 34a:9–10. The words of those who acquit and those who convict: two records. So that if an acquitter later finds a reason to convict, it is disregarded. The flags mark an acquitter and a new reason to convict. -/
namespace Talmud.TwoScribesRecordBothSides
open Catalog

def paragraph9 : List String := ["תא", "שמע", "שני", "סופרי", "הדיינין", "עומדין", "לפניהן", "אחד", "מן", "הימין", "ואחד", "מן", "השמאל", "וכותבין", "דברי", "המזכין", "ודברי", "המחייבין"]
def paragraph10 : List String := ["בשלמא", "דברי", "המחייבין", "למחר", "חזו", "טעמא", "אחרינא", "ובעו", "למעבד", "הלנת", "דין", "אלא", "דברי", "המזכין", "מאי", "טעמא", "לאו", "משום", "דאי", "חזו", "טעמא", "אחרינא", "לחובה", "לא", "משגחינן", "בהו"]

def words : List String := paragraph9 ++ paragraph10
abbrev scribesFor (acquit convict : Bool) : Nat := (if acquit then 1 else 0) + (if convict then 1 else 0)
abbrev counted (acquitter newReasonToConvict : Bool) : Bool := !(acquitter && newReasonToConvict)

theorem textualCase  :
    ((words.drop 13).take 5 = ["וכותבין", "דברי", "המזכין", "ודברי", "המחייבין"]) ∧
    (scribesFor true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 40).take 4 = ["לחובה", "לא", "משגחינן", "בהו"]) ∧
    (counted true true = false ∧ counted false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoScribesRecordBothSides
