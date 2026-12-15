import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 1:3:10. The first flag marks the main limbs, the second a dispute over them. Rebbi Joḥanan ben Marius explains: because of the dispute, they are left out. View 0 requires a bill of manumission for a slave freed by losing a limb, view 1 does not; the flag marks the lost limb. -/
namespace Talmud.WhyLimbsAreNotListed
open Catalog

def words : List String := ["וְלָמָּה", "לֹא", "תַנִּינָן.", "בְּרָאשֵׁי", "אֵיבָרִים", "שֶׁאֵינָן", "חוֹזְרִין.", "אָמַר", "רִבִּי", "יוֹחָנָן", "בֶּן", "מַרֵיָיה.", "מִפְּנֵי", "הַמַּחֲלוֹקֶת.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "צָרִיךְ", "גֵּט", "שִׁיחְרוּר.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "צָרִיךְ", "גֵּט", "שִׁחְרוּר."]

abbrev listed (limbs disputed : Bool) : Bool := limbs && !disputed
abbrev needsBill (view : Nat) (limbLost : Bool) : Bool := limbLost && decide (view = 0)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-johanan-b-marius» then decide ((words.drop 8).take 4 = ["רִבִּי", "יוֹחָנָן", "בֶּן", "מַרֵיָיה."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rebbi-johanan-b-marius» = true ∧
     (words.drop 12).take 2 = ["מִפְּנֵי", "הַמַּחֲלוֹקֶת."]) ∧
    (listed l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rebbi-johanan-b-marius» = true ∧
     (words.drop 23).take 3 = ["אֵין", "צָרִיךְ", "גֵּט"]) ∧
    (needsBill 1 l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.WhyLimbsAreNotListed
