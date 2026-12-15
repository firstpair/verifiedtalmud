import VerifiedTalmud.Catalog
/-! 21a:7. Treat the head and another limb as separate possible exposures. The model records a risk described by Rava. Hold movement fixed and examine only the mechanism attributed to confidence on the broad surface. -/
namespace Talmud.WhyRavaOmitsTheDoors
open Catalog

def words : List String := ["רבא", "אמר", "לא", "היו", "מביאין", "דלתות", "כל", "עיקר", "שמפני", "שדעתו", "של", "תינוק", "גסה", "עליו", "שמא", "יוציא", "ראשו", "או", "אחד", "מאבריו", "ויטמא"]

abbrev concern (door head limb : Bool) := door && (head || limb)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (h l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["לא", "היו", "מביאין", "דלתות", "כל", "עיקר"] ∧
     (words.drop 14).take 7 = ["שמא", "יוציא", "ראשו", "או", "אחד", "מאבריו", "ויטמא"]) ∧
    (concern true h l = false ↔ h = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence (h l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 6 = ["שמפני", "שדעתו", "של", "תינוק", "גסה", "עליו"]) ∧
    (concern true h l ≠ concern false h l ↔ h = true ∨ l = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

end Talmud.WhyRavaOmitsTheDoors
