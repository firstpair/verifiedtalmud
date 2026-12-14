import VerifiedTalmud.Catalog
/-! 31b:6. The flag marks the view, attributed to Rabbi Meir, that the High Priest sanctifies hands and feet twice for each change of garments. The day has five changes of garments; on the two-sanctification view that makes ten, while the mishna’s single sanctification makes five. -/
namespace Talmud.TwoSanctificationsPerGarment
open Catalog

def words : List String := ["גמ׳", "אמרוה", "רבנן", "קמיה", "דרב", "פפא", "הא", "דלא", "כר\"מ", "דאי", "ר\"מ", "כיון", "דאמר", "תרי", "קידושי", "אלבישה", "עביד", "להו", "הכא", "נמי", "ליעביד", "תרי", "קידושי", "אלבישה"]

abbrev sanctifications (twoPerChange : Bool) (changes : Nat) : Nat := if twoPerChange then 2 * changes else changes

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 5 = ["אמרוה", "רבנן", "קמיה", "דרב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 5 = ["תרי", "קידושי", "אלבישה", "עביד", "להו"]) ∧
    (sanctifications true 1 = 2 ∧ sanctifications false 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 6 = ["הכא", "נמי", "ליעביד", "תרי", "קידושי", "אלבישה"]) ∧
    (sanctifications true 5 = 10 ∧ sanctifications false 5 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSanctificationsPerGarment
