import VerifiedTalmud.Catalog
/-! 23b:11–12. First flag: the victim entered with permission; second: the ox killed him. Without permission the owner is exempt from ransom, though the ox is stoned. First flag: it happened in the owner’s domain; second: the matter is the ox’s death penalty. “What do you want in my domain” exempts the owner from payment, but is not said with regard to killing the ox. -/
namespace Talmud.NoRansomWhenEnteringWithoutPermission
open Catalog

def paragraph11 : List String := ["ומנא", "תימרא", "דתניא", "הנכנס", "לחצר", "בעל", "הבית", "שלא", "ברשות", "ונגחו", "שורו", "של", "בעל", "הבית", "ומת", "השור", "בסקילה", "ובעלים", "פטורים", "מן", "הכופר"]
def paragraph12 : List String := ["בעלים", "פטורין", "מן", "הכופר", "מ\"ט", "דאמר", "ליה", "ברשותי", "מאי", "בעית", "שורו", "נמי", "לימא", "ליה", "מאי", "בעית", "ברשותי", "אלא", "לענין", "קטלא", "לא", "אמרינן"]

def words : List String := paragraph11 ++ paragraph12
abbrev ransomDue (withPermission killed : Bool) : Bool := withPermission && killed
abbrev oxExempt (inOwnersYard capital : Bool) : Bool := inOwnersYard && !capital

theorem textualCase (k : Bool) :
    ((words.drop 17).take 4 = ["ובעלים", "פטורים", "מן", "הכופר"]) ∧
    (ransomDue false k = false ∧ ransomDue true true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (c : Bool) :
    ((words.drop 38).take 5 = ["אלא", "לענין", "קטלא", "לא", "אמרינן"]) ∧
    (oxExempt true true = false ∧ oxExempt true false = true ∧ oxExempt false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NoRansomWhenEnteringWithoutPermission
