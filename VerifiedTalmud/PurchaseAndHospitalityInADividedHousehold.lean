import VerifiedTalmud.Catalog
/-! 2:2:6–7. In the two mixed cases the first component tracks purchase from him and the second hospitality in the household. Service by a haver creates a presumption of tithing at the meal. Mere reclining can be explained by private stipulations. -/
namespace Talmud.PurchaseAndHospitalityInADividedHousehold
open Catalog

def paragraph6 : List String := ["הוּא", "נֶאֱמָן", "וְאִשְׁתּוֹ", "אֵינָהּ", "נֶאֱמָנֶת", "לוֹקְחִין", "מִמֶּנּוּ", "וְאֵין", "מִתְאָרְחִין", "אֶצְלוֹ.", "אֲבָל", "אָמְרוּ", "הֲרֵי", "הוּא", "כְדָר", "עִם", "הַנָּחָשׁ", "בִּכְפִיפָה.", "אִשְׁתּוֹ", "נֶאֱמָנֶת", "וְהוּא", "אֵינוֹ", "נֶאֱמָן", "מִתְאָרְחִין", "אֶצְלוֹ", "וְאֵין", "לוֹקְחִין", "מִמֶּנּוּ", "אֲבָל", "אָמְרוּ", "תָבוֹא", "מְאֵירָה", "לְמִי", "שֶׁאִשְׁתּוֹ", "נֶאֱמָנֶת", "וְהוּא", "אֵינוֹ", "נֶאֱמָן."]
def paragraph7 : List String := ["תַּנִּי", "לֹא", "יְשַׁמֵּשׁ", "חָבֵר", "בְּמִשְׁתֶּה", "עַם", "הָאָרֶץ", "וְלֹא", "בִסְעוּדַת", "עַם", "הָאָרֶץ", "אֶלָּא", "אִם", "כֵּן", "הָיָה", "הַכֹּל", "מְתוּקָּן", "וּמְעוּשָּׂר", "מִתַּחַת", "יָדוֹ", "וַאֲפִילוּ", "מֵינֶיקֶת", "שֶׁל", "יַיִן.", "וְאִם", "שִׁימֵּשׁ", "חָבֵר", "בְּמִשְׁתֶּה", "עַם", "הָאָרֶץ", "וּבִסְעוּדַת", "עַם", "הָאָרֶץ", "הֲרֵי", "זוּ", "חֲזָקָה", "לְמַעְשְׂרוֹת.", "רָאוּ", "אוֹתוֹ", "מֵיסַב", "אֵינָהּ", "חֲזָקָה", "אֲנִי", "אוֹמֵר", "עַל", "הַתְּנָאִין", "שֶׁבְּלִבּוֹ", "הוּא", "מֵיסַב.", "בְּנוֹ", "מֵיסַב", "אֶצְלוֹ", "צָרִיךְ", "לְעַשֵּׂר", "עַל", "יָדָיו.", "חֲבֵירוֹ", "אֵינוֹ", "צָרִיךְ", "לְעַשֵּׂר", "עַל", "יָדָיו."]

def words : List String := paragraph6 ++ paragraph7
abbrev trust369 (husband wife : Bool) := (husband, wife)
abbrev evidence369 (serves : Bool) (mealTithed privateTerms : Bool) := if serves then mealTithed else mealTithed || privateTerms

theorem textualCase (h : Bool) :
    ((words.drop 5).take 5 = ["לוֹקְחִין", "מִמֶּנּוּ", "וְאֵין", "מִתְאָרְחִין", "אֶצְלוֹ."] ∧
     (words.drop 23).take 5 = ["מִתְאָרְחִין", "אֶצְלוֹ", "וְאֵין", "לוֹקְחִין", "מִמֶּנּוּ"]) ∧
    (trust369 h (!h) = (h, !h) ∧ trust369 h (!h) ≠ trust369 (!h) h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    ((words.drop 71).take 4 = ["הֲרֵי", "זוּ", "חֲזָקָה", "לְמַעְשְׂרוֹת."] ∧
     (words.drop 75).take 5 = ["רָאוּ", "אוֹתוֹ", "מֵיסַב", "אֵינָהּ", "חֲזָקָה"]) ∧
    ((∀ m t : Bool, evidence369 true m t = true → m = true) ∧ evidence369 false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PurchaseAndHospitalityInADividedHousehold
