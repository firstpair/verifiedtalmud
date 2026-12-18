import VerifiedTalmud.Catalog
/-! 9:2:9. The flag says whether they were given as distribution. Then not. -/
namespace Talmud.CitiesOfRefugeAndTheHeifer
open Catalog

def words : List String := ["עָרֵי", "מִקְלָט", "מַה", "הֵן.", "אִין", "תֵּימַר.", "לְמַחֲלוֹקֶת", "נִיתְּנוּ.", "מֵבִיאוֹת", "עֶגְלָה", "עֲרוּפָה.", "אִין", "תֵּימַר.", "לְבֵית", "דִּירָה", "נִיתְּנוּ.", "אֵינָן", "מֵבִיאוֹת", "עֶגְלָה", "עֲרוּפָה."]

abbrev brings2714 (distribution : Bool) : Bool := distribution

theorem textualCase  :
    ((words.drop 0).take 4 = ["עָרֵי", "מִקְלָט", "מַה", "הֵן."]) ∧
    (brings2714 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 9 = ["אִין", "תֵּימַר.", "לְבֵית", "דִּירָה", "נִיתְּנוּ.", "אֵינָן", "מֵבִיאוֹת", "עֶגְלָה", "עֲרוּפָה."]) ∧
    (brings2714 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CitiesOfRefugeAndTheHeifer
