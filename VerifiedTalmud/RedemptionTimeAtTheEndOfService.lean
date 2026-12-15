import VerifiedTalmud.Catalog
/-! 19a:10. Assume redemption requires some positive duration under Rabbi Yose son of Rabbi Yehuda’s reading. Use discrete time units to identify the exact last qualifying instant. -/
namespace Talmud.RedemptionTimeAtTheEndOfService
open Catalog

def words : List String := ["מאי", "ר'", "יוסי", "בר'", "יהודה", "דתניא", "יעדה", "והפדה", "צריך", "שיהא", "שהות", "ביום", "כדי", "פדייה"]

abbrev time59 (finish now required : Nat) := now + required ≤ finish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 2).take 3 = ["יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (r f : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 6).take 8 = ["יעדה", "והפדה", "צריך", "שיהא", "שהות", "ביום", "כדי", "פדייה"]) ∧
    (0 < r → ¬ time59 f f r) := by
  refine ⟨by decide, ?_⟩
  unfold time59
  omega

theorem consequence (f n r : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 8).take 6 = ["צריך", "שיהא", "שהות", "ביום", "כדי", "פדייה"]) ∧
    ((time59 f n r ∧ ¬ time59 f (n+1) r) ↔ n+r = f) := by
  refine ⟨by decide, ?_⟩
  unfold time59
  omega

end Talmud.RedemptionTimeAtTheEndOfService
