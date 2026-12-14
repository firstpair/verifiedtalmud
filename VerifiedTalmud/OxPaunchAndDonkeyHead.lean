import VerifiedTalmud.Catalog
/-! 60a:6. The first flag marks a large paunch, the second large hooves; an ox fits his description only with both, and the donkey is the opposite. The first flag marks that the animal matches the description, the second that it was sold by that description; a sale by description holds only if the animal matches it. -/
namespace Talmud.OxPaunchAndDonkeyHead
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "שור", "כרסתן", "ופרסתן", "רב", "רישיה", "ורב", "גנובתיה", "וחילופא", "בחמרא", "למאי", "נפקא", "מינה", "למקח", "וממכר"]

abbrev oxAsDescribed (largePaunch largeHooves : Bool) := largePaunch && largeHooves
abbrev saleHolds (matchesDescription soldByDescription : Bool) := matchesDescription || !soldByDescription

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 3 = ["שור", "כרסתן", "ופרסתן"]) ∧
    (oxAsDescribed true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 5 = ["למאי", "נפקא", "מינה", "למקח", "וממכר"]) ∧
    (saleHolds m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OxPaunchAndDonkeyHead
