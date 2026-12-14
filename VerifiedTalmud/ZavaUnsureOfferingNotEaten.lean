import VerifiedTalmud.Catalog
/-! 8b:6–8. A discharge on one or two days brings no offering; only three consecutive days make a zava who brings one. The flags mark a zava unsure of her days and one whose bleeding opens on the seventh or eighth day. The uncertain zava’s offering is eaten only in those two cases. -/
namespace Talmud.ZavaUnsureOfferingNotEaten
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "כל", "הטועות", "זבות", "מביאות", "קרבן", "ואינו", "נאכל", "חוץ", "מפתחה", "שבעה", "ופתחה", "שמונה", "שמביאות", "קרבן", "ונאכל"]
def paragraph7 : List String := ["אטו", "כל", "הטועות", "זבות", "ותו", "יום", "אחד", "ושני", "ימים", "בת", "איתויי", "קרבן", "היא"]
def paragraph8 : List String := ["אלא", "כל", "זבות", "הטועות", "מביאות", "קרבן", "ואינו", "נאכל", "חוץ", "מפתחה", "שבעה", "ופתחה", "שמונה", "שמביאות", "קרבן", "ונאכל:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev bringsOffering (days : Nat) : Bool := decide (3 ≤ days)
abbrev offeringEaten (unsure opensSevenOrEight : Bool) := !unsure || opensSevenOrEight

theorem textualCase  :
    ((words.drop 21).take 9 = ["ותו", "יום", "אחד", "ושני", "ימים", "בת", "איתויי", "קרבן", "היא"]) ∧
    (bringsOffering 1 = false ∧ bringsOffering 2 = false ∧ bringsOffering 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    ((words.drop 30).take 8 = ["אלא", "כל", "זבות", "הטועות", "מביאות", "קרבן", "ואינו", "נאכל"]) ∧
    (offeringEaten true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ZavaUnsureOfferingNotEaten
