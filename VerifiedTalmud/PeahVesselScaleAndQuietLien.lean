import VerifiedTalmud.Catalog
/-! 8:7:5–7. Rank glass, copper alloy, silver and gold from zero to three. Restrict the calculation to the listed vessels, leaving the personal clothing exception separate. For the pledged assets only, use the wife as the example of an unpressing creditor. Other denotes the analogous unpressing debt in the inference. -/
namespace Talmud.PeahVesselScaleAndQuietLien
open Catalog

def paragraph5 : List String := ["תַּנִּי", "מִשְׁתַּמֵּשׁ", "בִּכְלֵי", "זָהָב", "נוֹתְנִין", "לוֹ", "כְלֵי", "כֶסֶף.", "כְּלֵי", "כֶסֶף", "נוֹתְנִין", "לוֹ", "כְלֵי", "נְחוֹשֶׁת", "כְּלֵי", "נְחוֹשֶׁת", "נוֹתְנִין", "לוֹ", "כְלֵי", "זְכוּכִית.", "אָמַר", "רִבִּי", "מָנָא", "כְּלֵי", "כֶסֶף", "וּכְלֵי", "זְכוּכִית", "בְּגוּפֵיהֶן.", "וְהָתַנִּי", "הָיָה", "מִשְׁתַּמֵּשׁ", "בִּכְלֵי", "מִילַת", "נוֹתְנִין", "לוֹ", "כְלֵי", "מִילַת.", "כַּאן", "בְּגוּפוֹ", "וְכַאן", "בִּשְׁאֶינוֹ", "גוּפוֹ."]
def paragraph6 : List String := ["חַד", "מִן", "אִילֵּין", "דִּנְשִׂייוּתָא", "אִיתְנְחָת", "מִן", "נִיכְסוֹי", "וַהֲווֹן", "זָכִין", "לֵיהּ", "בְּמָאן", "דִּחְסָף", "וְהוּא", "אֲכַל", "וּמוֹתִיב.", "אָמַר", "לֵיהּ", "אַסְיָא", "עִיקָּר", "תַּבְשִׁילָה", "לָא", "מִן", "גַּוְא", "לָפַּסָּא", "הוּא", "אֲכִיל", "מִן", "לָפַצָּא."]
def paragraph7 : List String := ["עַד", "כְּדוֹן", "בְּבַעַל", "חוֹב", "שֶׁהוּא", "דוֹחֵק", "אֲפִילוּ", "בְּבַעַל", "חוֹב", "שֶׁאֵינוֹ", "דוֹחֵק.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא", "הָיוּ", "מְמוּשְׁכָּנִין", "לִכְתוּבַת", "אִשְתּוֹ", "אוֹ", "לְבַעַל", "חוֹבוֹ.", "וְדָא", "אִשָּׁה", "לֹא", "כְּבַעַל", "חוֹב", "שֶׁאֵינוֹ", "דוֹחֵק", "הוּא", "אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לִמְכּוֹר."]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev replacement (grade : Nat) := grade - 1
abbrev protectedLien (marriage pressing other : Bool) := marriage || pressing || other

theorem textualCase (g : Nat) :
    ((words.drop 0).take 8 = ["תַּנִּי", "מִשְׁתַּמֵּשׁ", "בִּכְלֵי", "זָהָב", "נוֹתְנִין", "לוֹ", "כְלֵי", "כֶסֶף."] ∧
     (words.drop 8).take 12 = ["כְּלֵי", "כֶסֶף", "נוֹתְנִין", "לוֹ", "כְלֵי", "נְחוֹשֶׁת", "כְּלֵי", "נְחוֹשֶׁת", "נוֹתְנִין", "לוֹ", "כְלֵי", "זְכוּכִית."]) ∧
    (1 ≤ g → g ≤ 3 → replacement g + 1 = g ∧ replacement g ≤ 2) := by
  refine ⟨by decide, ?_⟩
  unfold replacement
  omega

theorem consequence (p : Bool) :
    ((words.drop 76).take 5 = ["אֲפִילוּ", "בְּבַעַל", "חוֹב", "שֶׁאֵינוֹ", "דוֹחֵק."] ∧
     (words.drop 91).take 12 = ["וְדָא", "אִשָּׁה", "לֹא", "כְּבַעַל", "חוֹב", "שֶׁאֵינוֹ", "דוֹחֵק", "הוּא", "אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לִמְכּוֹר."]) ∧
    (protectedLien true false false = true ∧ protectedLien false p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PeahVesselScaleAndQuietLien
