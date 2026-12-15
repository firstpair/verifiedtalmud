import VerifiedTalmud.Catalog
/-! 2:2:3–4. Model only the benefit Abbin reports from the rabbis there. His patronymic is unspecified. Assume redemption transfers sanctity to a suitable ordinary sela. Test the remaining obstacle to shekel designation. -/
namespace Talmud.PledgeAvoidedAndTitheTransferred
open Catalog

def paragraph3 : List String := ["מַה", "נֶהֱנֶה.", "אָמַר", "רִבִּי", "אַבִּין", "בְּשֵׁם", "רַבָּנִן", "דְּתַמָּן.", "מִכֵּיוָן", "שֶׁבֵּית", "דִּין", "רְאוּיִין", "לְמַשְׁכֵּן", "וְלֹא", "מִישְׁכֵּינוֹ", "כְּמִי", "שֶׁנֶּהֱנֶה."]
def paragraph4 : List String := ["כָּתוּב", "אַךְ", "בְּכוֹר", "אֲשֶׁר", "יְבֻכַּר", "לַיי", "בִּבְהֵמָה", "לֹא", "יַקְדִּישׁ", "אִישׁ", "אוֹתוֹ.", "כָּל", "שֶׁהוּא", "קוֹדֶשׁ", "אֵין", "קְדושָּׁה", "חָלָה", "עָלָיו.", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "מֵבִיא", "סֶלַע", "שֶׁלְחוּלִין", "וְאוֹמֵר.", "מָעוֹת", "מַעֲשֵׂר", "שֵׁינִי", "בְּכָל", "מָקוֹם", "שֶׁהֵן", "מְחוּלָלִין", "עַל", "סֶלַע", "זוֹ", "וְאוֹתָן", "נִתְפַּסִּין", "לְשֵׁם", "שֵׁינִי", "וְהַשְּׁאָר", "נַעֲשִׂין", "שְׁקָלִים."]

def words : List String := paragraph3 ++ paragraph4
abbrev avoided (eligible seized : Bool) := eligible && !seized
abbrev canDesignate (tithe redeemed : Bool) := !(tithe && !redeemed)

theorem textualCase (e : Bool) :
    ((words.drop 2).take 15 = ["אָמַר", "רִבִּי", "אַבִּין", "בְּשֵׁם", "רַבָּנִן", "דְּתַמָּן.", "מִכֵּיוָן", "שֶׁבֵּית", "דִּין", "רְאוּיִין", "לְמַשְׁכֵּן", "וְלֹא", "מִישְׁכֵּינוֹ", "כְּמִי", "שֶׁנֶּהֱנֶה."]) ∧
    (avoided e false = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    ((words.drop 28).take 7 = ["כָּל", "שֶׁהוּא", "קוֹדֶשׁ", "אֵין", "קְדושָּׁה", "חָלָה", "עָלָיו."] ∧
     (words.drop 48).take 11 = ["מְחוּלָלִין", "עַל", "סֶלַע", "זוֹ", "וְאוֹתָן", "נִתְפַּסִּין", "לְשֵׁם", "שֵׁינִי", "וְהַשְּׁאָר", "נַעֲשִׂין", "שְׁקָלִים."]) ∧
    (canDesignate true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PledgeAvoidedAndTitheTransferred
