import VerifiedTalmud.Catalog
/-! 3:4:4. Rebbi Yose’s baraita: no, lest they soil the first fruits. The baraita’s Rebbi Yose is taken as the Tanna Rabbi Yose ben Ḥalafta. The flags mark pigeons on top and pigeons hung at the side. They were hung on the outside of the baskets. -/
namespace Talmud.PigeonsHungBesideTheBaskets
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "יוֹסֵי.", "לֹא", "הָיוּ", "נוֹתְנִין", "אֶת", "הַגּוֹזְלוֹת", "עַל", "גַּבֵּי", "הַסַּלִּין", "שֶׁלֹּא", "יְנַבְּלוּ", "הַבִּיכּוּרִין", "אֶלָּא", "תוֹלֶה", "אוֹתָן", "חוּץ", "לַסַּלִּים."]

abbrev placementOk (onTop hung : Bool) : Bool := hung && !onTop

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["תַּנֵּי", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 8 = ["לֹא", "הָיוּ", "נוֹתְנִין", "אֶת", "הַגּוֹזְלוֹת", "עַל", "גַּבֵּי", "הַסַּלִּין"]) ∧
    (placementOk true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 5 = ["אֶלָּא", "תוֹלֶה", "אוֹתָן", "חוּץ", "לַסַּלִּים."]) ∧
    (placementOk false true = true ∧ placementOk false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PigeonsHungBesideTheBaskets
