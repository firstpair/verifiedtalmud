import VerifiedTalmud.Catalog
/-! 8:10:6. True records invalidity for the disputed defect. A reading limited to marital stringency agrees with invalidity here and leaves the collection document valid. The rival explanation restricts invalidity to collection. Given invalidity somewhere, excluding both asymmetries forces invalidity in both cases. -/
namespace Talmud.WhyBothDocumentsNeedTheRule
open Catalog

def words : List String := ["תַּנִּיתָהּ", "הָכָא", "וְתַנִּינָתָהּ", "תַּמָּן", "כָּשֵׁר.", "הֲוֵי", "צְרִיכָה", "מִיתְנַיָיא", "תַּמָּן.", "אִילּוּ", "תַנִּינָתָהּ", "הָכָא", "וְלֹא", "תַנִּינָתָהּ", "תַּמָּן", "הֲוִינָן", "אָמְרִין.", "הָכָא", "עַל", "שֶׁהוּא", "חוֹמֶר", "בָּעֲרָיוֹת", "פָּסוּל.", "תַּמָּן", "עַל", "יְדֵי", "שֶׁאֵינוֹ", "חוֹמֶר", "בָּעֲרָיוֹת", "כָּשֵׁר.", "הֲוֵוי", "צְרִיכָה", "מִיתְנַיָיא", "תַּמָּן.", "אוֹ", "אִילּוּ", "מִיתְנַיָיא", "תַּמָּן", "וְלֹא", "מַתְנִינָן", "הָכָא", "הֲוִינָן", "אָמְרִין.", "תַּמָּן", "עַל", "יְדֵי", "שֶׁהוּא", "גוֹבֶה", "בוֹ", "פָּסוּל.", "וְהָכָא", "עַל", "יְדֵי", "שֶׁאֵינוֹ", "גוֹבֶה", "בוֹ", "כָּשֵׁר.", "הֲוֵוי", "צְרִיכָה", "מִיתְנַיָיא", "הָכָא", "וְצוֹרְכָה", "מִיתְנַיָיא", "תַּמָּן."]

abbrev local1060 (marital monetary : Bool) := marital && !monetary
abbrev other1060 (marital monetary : Bool) := monetary && !marital

theorem textualCase (m : Bool) :
    ((words.drop 17).take 6 = ["הָכָא", "עַל", "שֶׁהוּא", "חוֹמֶר", "בָּעֲרָיוֹת", "פָּסוּל."] ∧
     (words.drop 23).take 7 = ["תַּמָּן", "עַל", "יְדֵי", "שֶׁאֵינוֹ", "חוֹמֶר", "בָּעֲרָיוֹת", "כָּשֵׁר."]) ∧
    (local1060 true m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 43).take 7 = ["תַּמָּן", "עַל", "יְדֵי", "שֶׁהוּא", "גוֹבֶה", "בוֹ", "פָּסוּל."] ∧
     (words.drop 50).take 7 = ["וְהָכָא", "עַל", "יְדֵי", "שֶׁאֵינוֹ", "גוֹבֶה", "בוֹ", "כָּשֵׁר."] ∧
     (words.drop 57).take 7 = ["הֲוֵוי", "צְרִיכָה", "מִיתְנַיָיא", "הָכָא", "וְצוֹרְכָה", "מִיתְנַיָיא", "תַּמָּן."]) ∧
    (((a = true ∨ b = true) ∧ local1060 a b = false ∧ other1060 a b = false) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WhyBothDocumentsNeedTheRule
