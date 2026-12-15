import VerifiedTalmud.Catalog
/-! 5:7:1. The first flag marks an eruv made by the owner, the second one made by the villagers. Their eruv does not allow it. Then his produce has his status and may be brought. -/
namespace Talmud.ProduceFollowsTheOwnersEruv
open Catalog

def words : List String := ["משנה:", "מִי", "שֶׁהָיוּ", "פֵירוֹתָיו", "בְּעִיר", "אַחֶרֶת", "וְעֵירְבוּ", "בְנֵי", "אוֹתָהּ", "חָעִיר", "לָבוֹא", "אֶצְלוֹ", "לֹא", "יָבִיאוּ", "לוֹ", "מִפֵּירוֹתָיו.", "וְאִם", "עֵירֵב", "הוּא", "הֲרֵי", "פֵרוֹתָיו", "כָּמוֹהוּ:"]

abbrev mayBring (ownerMadeEruv villagersMadeEruv : Bool) : Bool := ownerMadeEruv

theorem textualCase (v : Bool) :
    ((words.drop 6).take 10 = ["וְעֵירְבוּ", "בְנֵי", "אוֹתָהּ", "חָעִיר", "לָבוֹא", "אֶצְלוֹ", "לֹא", "יָבִיאוּ", "לוֹ", "מִפֵּירוֹתָיו."]) ∧
    (mayBring false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    ((words.drop 16).take 6 = ["וְאִם", "עֵירֵב", "הוּא", "הֲרֵי", "פֵרוֹתָיו", "כָּמוֹהוּ:"]) ∧
    (mayBring true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ProduceFollowsTheOwnersEruv
