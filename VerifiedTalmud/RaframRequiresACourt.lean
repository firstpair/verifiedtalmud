import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:9. Assume all other documentary conditions. Ravina proposes accepting a gathering. Rafram invokes the requirement of a court. Neither personal name specifies a generation. Test the implication for any gathering, with the converse depending on court status. -/
namespace Talmud.RaframRequiresACourt
open Catalog

def words : List String := ["רבינא", "סבר", "לאכשורי", "בכנופיאתה", "דארמאי", "א\"ל", "רפרם", "ערכאות", "תנן"]

abbrev forum1958 (strict group court : Bool) := group && (!strict || court)

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 0).take 1 = ["רבינא"]) else
  if p = «rafram-unspecified» then decide ((words.drop 6).take 1 = ["רפרם"]) else
  false

theorem textualCase (g c : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     inPassage «rafram-unspecified» = true ∧
     (words.drop 0).take 5 = ["רבינא", "סבר", "לאכשורי", "בכנופיאתה", "דארמאי"] ∧
     (words.drop 7).take 2 = ["ערכאות", "תנן"]) ∧
    (forum1958 false g c ≠ forum1958 true g c ↔ g = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

theorem consequence (g c : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     inPassage «rafram-unspecified» = true ∧
     (words.drop 5).take 4 = ["א\"ל", "רפרם", "ערכאות", "תנן"]) ∧
    ((forum1958 true g c = true → forum1958 false g c = true) ∧ (forum1958 false g c = true → (forum1958 true g c = true ↔ c = true))) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

end Talmud.RaframRequiresACourt
