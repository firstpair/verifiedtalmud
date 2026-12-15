import VerifiedTalmud.Catalog
/-! 60a:4–5. Compare incidental pooling and intentional blending for the same seller. The cheaper flag marks new produce costing less per measure. Storage tracks the stated reason even when the new produce costs more. -/
namespace Talmud.MixingAndTheBuyersStoragePreference
open Catalog

def paragraph4 : List String := ["התגר", "נוטל", "מה'", "גרנות", "ונותן", "לתוך", "מגורה", "אחת", "מה'", "גיתות", "ונותן", "לתוך", "פיטום", "אחד", "ובלבד", "שלא", "יהא", "מתכוין", "לערב:"]
def paragraph5 : List String := ["גמ׳", "ת\"ר", "אין", "צ\"ל", "חדשות", "מארבע", "וישנות", "משלש", "דאין", "מערבין", "אלא", "אפילו", "חדשות", "משלש", "וישנות", "מארבע", "אין", "מערבין", "מפני.", "שאדם", "רוצה", "לישנן:"]

def words : List String := paragraph4 ++ paragraph5
abbrev incidental (merchant deliberate : Bool) := merchant && !deliberate
abbrev concern (cheaper storage : Bool) := cheaper || storage

theorem textualCase (m : Bool) :
    ((words.drop 0).take 8 = ["התגר", "נוטל", "מה'", "גרנות", "ונותן", "לתוך", "מגורה", "אחת"] ∧
     (words.drop 14).take 5 = ["ובלבד", "שלא", "יהא", "מתכוין", "לערב:"]) ∧
    (incidental m false ≠ incidental m true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c s : Bool) :
    ((words.drop 23).take 4 = ["חדשות", "מארבע", "וישנות", "משלש"] ∧
     (words.drop 31).take 10 = ["חדשות", "משלש", "וישנות", "מארבע", "אין", "מערבין", "מפני.", "שאדם", "רוצה", "לישנן:"]) ∧
    (concern c s ≠ c ↔ c = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.MixingAndTheBuyersStoragePreference
