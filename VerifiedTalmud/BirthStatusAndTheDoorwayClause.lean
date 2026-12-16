import VerifiedTalmud.Catalog
/-! 4:4:1. The first coordinate marks the second sanction category. The second marks ordinary status in all respects. Hold conception before conversion fixed. Model the preferred setting as requiring both father and doorway. The text retains the same legal classification in each one-missing case. -/
namespace Talmud.BirthStatusAndTheDoorwayClause
open Catalog

def words : List String := ["משנה:", "הַגִּיּוֹרֶת", "שֶׁנִּתְגַּיְירָה", "בִתָּהּ", "עִמָּהּ", "וְזִינְתָה", "הֲרֵי", "זוֹ", "בְּחֶנֶק", "אֵין", "לָהּ", "לֹא", "פֶתַח", "בֵּית", "הָאָב", "וְלֹא", "מַאָה", "סֶלַע.", "הָיְתָה", "הוֹרָתָהּ", "שֶׁלֹּא", "בִקְדוּשָּׁה", "וְלֵידָתָהּ", "בִּקְדוּשָּׁה", "הֲרֵי", "זוֹ", "בִסְקִילָה", "אֵין", "לָהּ", "לֹא", "פֶתַח", "בֵּית", "הָאָב", "וְלֹא", "מַאָה", "סֶלַע.", "הָיְתָה", "הוֹרָתָהּ", "וְלֵידָתָהּ", "בִּקְדוּשָּׁה", "הֲרֵי", "הִיא", "כְבַת", "יִשְׂרָאֵל", "לְכָל", "דָּבָרֶיהָ.", "יֵשׁ", "לָהּ", "אָב", "וְאֵין", "לָהּ", "פֶּתַח", "בֵּית", "הָאָב", "יֵשׁ", "לָהּ", "פֶּתַח", "בֵּית", "הָאָב", "וְאֵין", "לָהּ", "אָב", "הֲרֵי", "זוֹ", "בִסְקִילָה.", "לֹא", "נֶאֱמַר", "פֶּתַח", "בֵּית", "הָאָב", "אֶלָּא", "לְמִצְוָה."]

abbrev status1069 (born conceived : Bool) := (born, born && conceived)
abbrev doorway1069 (father door : Bool) := father && door

theorem textualCase (b : Bool) :
    ((words.drop 1).take 17 = ["הַגִּיּוֹרֶת", "שֶׁנִּתְגַּיְירָה", "בִתָּהּ", "עִמָּהּ", "וְזִינְתָה", "הֲרֵי", "זוֹ", "בְּחֶנֶק", "אֵין", "לָהּ", "לֹא", "פֶתַח", "בֵּית", "הָאָב", "וְלֹא", "מַאָה", "סֶלַע."] ∧
     (words.drop 18).take 18 = ["הָיְתָה", "הוֹרָתָהּ", "שֶׁלֹּא", "בִקְדוּשָּׁה", "וְלֵידָתָהּ", "בִּקְדוּשָּׁה", "הֲרֵי", "זוֹ", "בִסְקִילָה", "אֵין", "לָהּ", "לֹא", "פֶתַח", "בֵּית", "הָאָב", "וְלֹא", "מַאָה", "סֶלַע."]) ∧
    ((status1069 b false).1 = b ∧ (status1069 b false).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f d : Bool) :
    ((words.drop 46).take 26 = ["יֵשׁ", "לָהּ", "אָב", "וְאֵין", "לָהּ", "פֶּתַח", "בֵּית", "הָאָב", "יֵשׁ", "לָהּ", "פֶּתַח", "בֵּית", "הָאָב", "וְאֵין", "לָהּ", "אָב", "הֲרֵי", "זוֹ", "בִסְקִילָה.", "לֹא", "נֶאֱמַר", "פֶּתַח", "בֵּית", "הָאָב", "אֶלָּא", "לְמִצְוָה."]) ∧
    (f ≠ d → doorway1069 f d = false ∧ (status1069 true true).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

end Talmud.BirthStatusAndTheDoorwayClause
