import VerifiedTalmud.Catalog
/-! 7:9:1. The mishna lists a man afflicted with boils, one with a polypus, a collector of dog dung, a copper smelter and a tanner: five. Rabbi Meir: even if he stipulated with her she may say she cannot bear it now. The Sages: she must accept it, except a man with boils. The first flag marks Rabbi Meir’s view, the second boils. -/
namespace Talmud.DefectsThatCompelDivorce
open Catalog

def words : List String := ["משנה:", "וְאֵילּוּ", "שֶׁכּוֹפִין", "אוֹתָן", "לְהוֹצִיא", "מוּכֵּי", "שְׁחִין", "וּבַעַל", "פּוֹלִיפּוּס", "וְהַמְקַמֵּץ", "וְהַמְצָרֵף", "נְחוֹשֶׁת", "וְהַבּוּרְסִי", "בֶּין", "שֶׁהָיוּ", "בָם", "עַד", "שֶׁלֹּא", "נִישְּׂאוּ", "וּבֵין", "מִשֶּׁנִּישְּׂאוֹ", "לָמָדוּ.", "וְעַל", "כּוּלָּן", "אָמַר", "רִבִּי", "מֵאִיר", "אַף", "עַל", "פִּי", "שֶׁהִתְנָה", "עִמָּהּ", "יְכוֹלָה", "הִיא", "שֶׁתֹּאמַר", "סְבוּרָה", "הָיִיתִי", "שֶׁאֲנִי", "יְכוֹלָה", "לְקַבֵּל", "עַכְשָׁיו", "אֵינִי", "יְכוֹלָה", "לְקַבֵּל.", "וַחֲכָמִים", "אוֹמְרִים", "מְקַבֶּלֶת", "הִיא", "עַל", "כָּרְחָהּ", "חוּץ", "מִמּוּכֶּה", "שְׁחִין", "מִפְּנֵי", "שֶׁמְּמִיקַּתּוּ.", "מַעֲשֶׂה", "בְצִידוֹן", "בְּבוּרְסִי", "אֶחָד", "שֶׁמֵּת", "וְהָיָה", "לוֹ", "אַח", "בּוּרְסִי", "אָמְרוּ", "חֲכָמִים", "יְכוֹלָה", "הִיא", "שֶׁתֹּאמַר", "לְאָחִיךָ", "הָיִיתִי", "יְכוֹלָה", "לְקַבֵּל", "וְלָךְ", "אֵינִי", "יְכוֹלָה", "לְקַבֵּל."]

abbrev compelled : List String := ["boils", "polypus", "dog-dung collector", "copper smelter", "tanner"]
abbrev mayRefuse (meir boils : Bool) : Bool := meir || boils

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 25).take 2 = ["רִבִּי", "מֵאִיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 8 = ["מוּכֵּי", "שְׁחִין", "וּבַעַל", "פּוֹלִיפּוּס", "וְהַמְקַמֵּץ", "וְהַמְצָרֵף", "נְחוֹשֶׁת", "וְהַבּוּרְסִי"]) ∧
    (compelled.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 44).take 9 = ["וַחֲכָמִים", "אוֹמְרִים", "מְקַבֶּלֶת", "הִיא", "עַל", "כָּרְחָהּ", "חוּץ", "מִמּוּכֶּה", "שְׁחִין"]) ∧
    (mayRefuse true b = true ∧ mayRefuse false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DefectsThatCompelDivorce
