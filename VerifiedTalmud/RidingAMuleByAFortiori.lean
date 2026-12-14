import VerifiedTalmud.Catalog
/-! 8:2:2–3. The first flag marks causing them to mate; placing them together alone is permitted. Garments that may be worn one over another are forbidden mixed; animals that may not be led together are surely forbidden as a mixed mount. The second flag marks the ban on leading them together. -/
namespace Talmud.RidingAMuleByAFortiori
open Catalog

def paragraph2 : List String := ["הלכה:", "בְּהֵמָה", "עִם", "בְּהֵמָה", "כו׳.", "יָכוֹל", "לֹא", "יְהֵא", "מַעֲמִיד", "זְכָרִים", "אֵצֶל", "הַנְּקֵיבוֹת", "וּנְקֵיבוֹת", "אֵצֶל", "זְכָרִים", "תַּלְמוּד", "לוֹמַר", "בְּהֶמְתְּךָ", "לֹא", "תַרְבִּיעַ.", "אֵין", "אַתְּ", "אָסוּר", "אֶלָּא", "מִלְּהַרְבִּיעַ", "אֲבָל", "מַעֲמִיד", "אַתְּ", "זְכָרִים", "אֵצֶל", "נְקֵיבוֹת", "וּנְקֵיבוֹת", "אֵצֶל", "זְכָרִים.", "וְכִי", "מַה", "עָשָׂה", "מַעֲשֶׂה", "לֹא", "כְשֶׁהִטִּיל", "וּלְפִי", "דַּעְתּוֹ", "הוּא", "מַטִּיל."]
def paragraph3 : List String := ["אִיסִּי", "בֶּן", "עֲקַבְּיָה", "אוֹמֵר", "אָסוּר", "לִרְכֹּב", "עַל", "גַּבֵּי", "פִרְדָּה", "מִקַּל", "וַחוֹמֶר.", "וּמַה", "אִם", "בִּבְגָדִים", "שֶׁאַתְּ", "מוּתָּר", "לִלְבּוֹשׁ", "זֶה", "עַל", "זֶה", "אַתְּ", "אוֹסֵר", "בְּתַעֲרוּבָתָן.", "בְּהֵמָה", "שֶׁאַתְּ", "אָסוּר", "לְהַנְהִיג", "בָּהּ", "בְּזוֹ", "עִם", "זוֹ", "לֹא", "כָּל", "שֶׁכֵּן", "אַתְּ", "אָסוּר", "לִרְכּוֹב", "עָלֶיהָ.", "וְהָא", "כְּתִיב", "וַיִּרְכְּיבוּ", "אִישׁ", "עַל", "פִּרְדּוֹ", "וַיָּנוּסוּ.", "אֵין", "לְמֵידִין", "מִן", "הַמַּלְכוּת.", "וְהָא", "כְתִיב", "וְהִרְכַּבְתֶּם", "אֶת", "שְׁלֹמֹה", "בְנִי", "עַל", "הַפִּרְדָּה", "אֲשֶׁר", "לִי.", "בִּירְיָה", "מִשֵּׁשֶׁת", "יְמֵי", "בְרֵאשִׁית", "הָיְתָה."]

def words : List String := paragraph2 ++ paragraph3
abbrev forbiddenAct (causedMating placedTogether : Bool) := causedMating && placedTogether
abbrev rideForbidden (garmentMixForbidden leadingTogetherForbidden : Bool) := garmentMixForbidden && leadingTogetherForbidden

def inPassage (p : Person) : Bool :=
  if p = «issy-b-aqabiah» then decide ((words.drop 44).take 4 = ["אִיסִּי", "בֶּן", "עֲקַבְּיָה", "אוֹמֵר"]) else
  if p = «king-solomon» then decide ((words.drop 95).take 4 = ["וְהִרְכַּבְתֶּם", "אֶת", "שְׁלֹמֹה", "בְנִי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «issy-b-aqabiah» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 20).take 11 = ["אֵין", "אַתְּ", "אָסוּר", "אֶלָּא", "מִלְּהַרְבִּיעַ", "אֲבָל", "מַעֲמִיד", "אַתְּ", "זְכָרִים", "אֵצֶל", "נְקֵיבוֹת"]) ∧
    (forbiddenAct false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l : Bool) :
    (inPassage «issy-b-aqabiah» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 75).take 7 = ["לֹא", "כָּל", "שֶׁכֵּן", "אַתְּ", "אָסוּר", "לִרְכּוֹב", "עָלֶיהָ."]) ∧
    (rideForbidden true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RidingAMuleByAFortiori
