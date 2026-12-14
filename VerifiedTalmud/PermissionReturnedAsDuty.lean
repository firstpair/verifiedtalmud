import VerifiedTalmud.Catalog
/-! 1:1:3. A true flag marks permission that came back after an intervening prohibition. The original permission leaves a free choice. The same pattern is applied in the paragraph to the levirate union. -/
namespace Talmud.PermissionReturnedAsDuty
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "פָּתַר", "מַתְנִיתָה.", "מַצּוֹת", "תֵּאָכֵל.", "מִצְוָה.", "לְפִי", "שֶׁהָיְתָה", "בִּכְלַל", "הֵיתֵר", "עַד", "שֶׁלֹּא", "הִקְדִּישָׁהּ.", "רוֹצֶה", "לוֹכַל", "אוֹכֵל.", "שֶׁלֹּא", "לוֹכַל", "אֵינוֹ", "אוֹכֵל.", "הִקְדִּישָׁהּ", "וְנֶאֶסְרָה", "קָרַב", "קוּמְצָהּ", "וְחָזְרָה", "וְהוּתְּרָה.", "יָכוֹל", "תַּחֲזוֹר", "לְהֵיתֵירָהּ", "הָרִאשׁוֹן.", "רוֹצֶה", "לוֹכַל", "אוֹכֵל.", "שֶׁלֹּא", "לוֹכַל", "אֵינוֹ", "אוֹכֵל.", "תַּלְמוּד", "לוֹמַר", "מַצּוֹת", "תֵּאָכֵל.", "מִצְוָה.", "כְּיוֹצֵא", "בוֹ", "יְבָמָהּ", "יָבֹא", "עָלֶיהָ.", "מִצְוָה.", "לְפִי", "שֶׁהָיְתָה", "בִּכְלַל", "הֵיתֵר", "עַד", "שֶׁלֹּא", "נִישֵּׂאת", "לְאָחִיו.", "רָצָה", "לִכְנוֹס", "כּוֹנֵס.", "שֶׁלֹּא", "לִכְנוֹס", "אֵינוֹ", "כוֹנֵס.", "נִשֵּׂאת", "לְאָחִיו", "וְנֶאֶסְרָה", "וּמֵת", "אָחִיו", "בְּלֹא", "בָנִים", "חָזְרָה", "וְהוּתְּרָה.", "יָכוֹל", "תַּחֲזוֹר", "לְהֵתֵירָהּ", "הָרִאשׁוֹן.", "רָצָה", "לִכְנוֹס", "כּוֹנֵס.", "שֶׁלֹּא", "לִכְנוֹס", "אֵינוֹ", "כוֹנֵס.", "תַּלְמוּד", "לוֹמַר", "יְבָמָהּ", "יָבֹא", "עָלֶיהָ.", "מִצְוָה."]

abbrev obligatory (returned : Bool) := returned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 0).take 3 = ["רִבִּי", "יוֹסֵי", "פָּתַר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 14).take 7 = ["רוֹצֶה", "לוֹכַל", "אוֹכֵל.", "שֶׁלֹּא", "לוֹכַל", "אֵינוֹ", "אוֹכֵל."]) ∧
    (obligatory r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 27).take 4 = ["יָכוֹל", "תַּחֲזוֹר", "לְהֵיתֵירָהּ", "הָרִאשׁוֹן."] ∧
     (words.drop 38).take 5 = ["תַּלְמוּד", "לוֹמַר", "מַצּוֹת", "תֵּאָכֵל.", "מִצְוָה."]) ∧
    (obligatory r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PermissionReturnedAsDuty
