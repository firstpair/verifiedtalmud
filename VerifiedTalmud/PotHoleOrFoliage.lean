import VerifiedTalmud.Catalog
/-! 22a:5. Each flag says whether that part is in the Land of Israel. The case has the hole inside the Land and the foliage outside. -/
namespace Talmud.PotHoleOrFoliage
open Catalog

def words : List String := ["נקבו", "בארץ", "ונופו", "בחוצה", "לארץ", "אביי", "אמר", "בתר", "נקבו", "אזלינן", "רבא", "אמר", "בתר", "נופו", "אזלינן"]

abbrev abayeRule (hole _foliage : Bool) := hole
abbrev ravaRule (_hole foliage : Bool) := foliage

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  false

theorem textualCase (h f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 3 = ["בתר", "נקבו", "אזלינן"] ∧
     (words.drop 12).take 3 = ["בתר", "נופו", "אזלינן"]) ∧
    (abayeRule h f ≠ ravaRule h f ↔ h ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["נקבו", "בארץ", "ונופו", "בחוצה", "לארץ"]) ∧
    (abayeRule true false = true ∧ ravaRule true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PotHoleOrFoliage
