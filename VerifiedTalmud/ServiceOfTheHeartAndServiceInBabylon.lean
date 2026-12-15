import VerifiedTalmud.Catalog
/-! 4:1:2. Compare prayer with physical Temple service only. Even if the latter is available it cannot fill the inward role. Exclude local Temple service in the Babylon example. The two questions give independent reasons to consider prayer. -/
namespace Talmud.ServiceOfTheHeartAndServiceInBabylon
open Catalog

def words : List String := ["הלכה:", "כְּתִיב", "לְאַהֲבָה", "אֶת", "יי", "אֱלֹהֵיכֶם", "וּלְעָבְדּוֹ", "בְּכָל", "לְבַבְכֶם", "וּבְכָל", "נַפְשְׁכֶם", "וְכִי", "יֵשׁ", "עֲבוֹדָה", "בְּלֵב.", "וְאֵי", "זוּ", "זוּ", "תְפִילָּה.", "וְכֵן", "הוּא", "אוֹמֵר", "אֱלָהָךְ", "דִּי", "אַנְתְּ", "פָּלַח", "לֵיהּ", "בִּתְדִירָא", "הוּא", "יְשֵׁיזְבִינֵּךְ.", "וְכִי", "יֵשׁ", "פּוּלְחָן", "בְּבָבֶל.", "וְאֵי", "זוּ", "זוּ", "תְפִילָּה."]

abbrev explains (prayer templeService inHeart : Bool) := prayer || (templeService && !inHeart)

theorem textualCase (p t : Bool) :
    ((words.drop 11).take 8 = ["וְכִי", "יֵשׁ", "עֲבוֹדָה", "בְּלֵב.", "וְאֵי", "זוּ", "זוּ", "תְפִילָּה."]) ∧
    (explains p t true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (p : Bool) :
    ((words.drop 30).take 8 = ["וְכִי", "יֵשׁ", "פּוּלְחָן", "בְּבָבֶל.", "וְאֵי", "זוּ", "זוּ", "תְפִילָּה."]) ∧
    ((explains p true true && explains p false false) = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ServiceOfTheHeartAndServiceInBabylon
