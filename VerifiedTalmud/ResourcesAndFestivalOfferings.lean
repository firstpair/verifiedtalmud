import VerifiedTalmud.Catalog
/-! 1:5:1–2. Many eaters with limited assets call for more peace offerings. The opposite combination favors burnt offerings. The two matched cases instead invoke the minimum and the measure of one’s means. The discussion now pairs wealth with generosity. Its explicit two-coin floor case combines poverty with a narrow hand. The poor but generous person receives a different citation. -/
namespace Talmud.ResourcesAndFestivalOfferings
open Catalog

def paragraph1 : List String := ["משנה:", "מִי", "שֶׁיֵּשׁ", "לֹו", "אוֹכְלִין", "מְרוּבִּין", "וּנְכָסִים", "מְמוּעָטִים", "מֵבִיא", "שְׁלָמִים", "מְרוּבִּין", "וְעוֹלוֹת", "מְמוּעָטוֹת.", "אוֹכְלִין", "מְעוּטִין", "וּנְכָסִים", "מְרוּבִּין", "מֵבִיא", "עוֹלוֹת", "מְרוּבּוֹת", "וּשְׁלָמִים", "מְמוּעָטִין.", "זֶה", "וְזֶה", "מְמוּעָטִין", "עַל", "זֶה", "נֶאֱמַר", "מָעָה", "כֶסֶף", "וּשְׁתֵּי", "כֶסֶף.", "זֶה", "וְזֶה", "מְרוּבִּין", "עַל", "זֶה", "נֶאֱמַר", "אִישׁ", "כְּמַתְּנַת", "יָדוֹ", "כְּבִרְכַּת", "יְיָ", "אֱלֹהֶיךָ", "אֲשֶׁר", "נָתַן", "לָךְ."]
def paragraph2 : List String := ["הלכה:", "עָנִי", "וְיָדוֹ", "רְחָבָה.", "קוֹרֵא", "אֲנִי", "עָלָיו.", "אִישׁ", "כְּמַתְּנַת", "יָדוֹ.", "עָשִׁיר", "וְיָדוֹ", "מְעוּטָה.", "קוֹרֵא", "אֲנִי", "עָלָיו.", "כְּבִרְכַּת", "יי", "אֱלֹהֶיךָ", "אֲשֶׁר", "נָתַן", "לָךְ.", "עָנִי", "וְיָדוֹ", "מְעוּטָה.", "עַל", "זֶה", "נֶאֱמַר.", "אֵין", "פָּחוּת", "מִשְׁתֵּי", "כֶסֶף."]

def words : List String := paragraph1 ++ paragraph2
inductive Plan where
  | minimum | morePeace | moreBurnt | generous
  deriving DecidableEq
def plan (many wealthy : Bool) :=
  if wealthy then (if many then Plan.generous else .moreBurnt)
  else (if many then Plan.morePeace else .minimum)
def floorApplies (wealthy generous : Bool) := !wealthy && !generous

theorem textualCase (m w : Bool) :
    ((words.drop 4).take 4 = ["אוֹכְלִין", "מְרוּבִּין", "וּנְכָסִים", "מְמוּעָטִים"] ∧
     (words.drop 13).take 4 = ["אוֹכְלִין", "מְעוּטִין", "וּנְכָסִים", "מְרוּבִּין"] ∧
     (words.drop 22).take 3 = ["זֶה", "וְזֶה", "מְמוּעָטִין"] ∧
     (words.drop 32).take 3 = ["זֶה", "וְזֶה", "מְרוּבִּין"]) ∧
    ((plan m w = .morePeace ↔ m = true ∧ w = false) ∧ (plan m w = .moreBurnt ↔ w = true ∧ m = false) ∧ (plan m w = .minimum ↔ m = false ∧ w = false) ∧ (plan m w = .generous ↔ m = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence (g : Bool) :
    ((words.drop 48).take 3 = ["עָנִי", "וְיָדוֹ", "רְחָבָה."] ∧
     (words.drop 57).take 3 = ["עָשִׁיר", "וְיָדוֹ", "מְעוּטָה."] ∧
     (words.drop 69).take 3 = ["עָנִי", "וְיָדוֹ", "מְעוּטָה."] ∧
     (words.drop 75).take 4 = ["אֵין", "פָּחוּת", "מִשְׁתֵּי", "כֶסֶף."]) ∧
    (floorApplies false g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ResourcesAndFestivalOfferings
