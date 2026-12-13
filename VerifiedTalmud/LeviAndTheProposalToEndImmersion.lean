import VerifiedTalmud.Catalog
/-! 3:4:9–10. Compare acting on the reported harm alone with treating the stated protective function as a reason to retain the rule. The two proposals diverge precisely when both considerations are present. Consider two proposed grounds, protection and study, each modeled as sufficient to block repeal. Their separate tests produce different decisions only if harm is present and exactly one ground holds. This comparison does not assert an actual vote. -/
namespace Talmud.LeviAndTheProposalToEndImmersion
open Catalog

def paragraph9 : List String := ["רִבִּי", "אָחָא", "בְשֵׁם", "תַּנְחוּם", "בֵּי", "רִבִּי", "חִיָיא", "בְּיוֹמוֹי", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "בִּיקְשׁוּ", "לַעֲקוֹר", "אֶת", "הַטְּבִילָה", "הַזֹּאת", "מִפְּנֵי", "נַשֵּׁי", "הַגָּלִיל", "שֶׁהָיוּ", "נֶעֱקָרוֹת", "מִפְּנֵי", "הַצִּינָּה.", "אָמַר", "לָהֶן", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "דָּבָר", "שֶׁהוּא", "גוֹדֵר", "אֶת", "יִשְׂרָאֵל", "מִן", "הָעֲבֵירָה", "אַתֶּם", "מְבַקְּשִׁים", "לַעֲקוֹר", "אוֹתוֹ.", "מַהוּ", "גוֹדֵר", "יִשְׂרָאֵל", "מִן", "הָעֲבֵירָה.", "מַעֲשֶׂה", "בְשׁוֹמֵר", "כְּרָמִים", "אֶחָד", "שֶׁבָּא", "לְהִיזָּקֵק", "עִם", "אֵשֶׁת", "אִישׁ.", "עַד", "שֶׁהֵן", "מְתַקְּינִין", "לָהֶן", "מָקוֹם", "אֵיכַן", "הֵן", "טוֹבְלִין", "עָבְרוּ", "הָעוֹבְרִין", "וְהַשָּׁבִין", "וּבָטְלָה", "הָעֲבֵירָה.", "מַעֲשֶׂה", "בְּאֶחָד", "שֶׁבָּא", "לְהִיזָּקֵק", "עִם", "שִׁפְחָתוֹ", "שֶׁל", "רִבִּי.", "אָמְרָה", "לוֹ", "אִם", "אֵין", "גְּבִירְתִּי", "טוֹבֶלֶת", "אֵינִי", "טוֹבֶלֶת.", "אָמַר", "לָהּ", "וְלֹא", "כִבְהֵמָה", "אַתְּ.", "אָמְרָה", "לוֹ", "וְלֹא", "שָׁמַעְתָּ", "בְּבָא", "עַל", "הַבְּהֵמָה", "שֶׁהוּא", "נִסְקַּל", "שֶׁנֶּאֱמַר", "כָּל", "שׁוֹכֵב", "עִם", "בְּהֵמָה", "מוֹת", "יוּמָת."]
def paragraph10 : List String := ["אָמַר", "רִבִּי", "חִיָיא", "בַּר", "וָוה", "כָּל", "עַצְמָן", "לֹא", "הִתְקִינוּ", "אֶת", "הַטְּבִילָה", "הַזֹּאת", "אֶלָּא", "מִפְּנֵי", "תַלְמוּד.", "שֶׁאִם", "אַתָּה", "אוֹמֵר", "לוֹ", "שֶׁהוּא", "מוּתָּר", "אַף", "הוּא", "אוֹמֵר", "אַף", "אֲנִי", "אֵלֵךְ", "וְאֶעֱשֵׂה", "צָרְכִי", "וּבָא", "וְשׁוֹנֶה", "כָל", "צוֹרְכוֹ", "וּמִתּוֹךְ", "שֶׁאַתָּה", "אוֹמֵר", "אָסוּר", "הוּא", "בָא", "וְשׁוֹנֶה", "כָל", "צוֹרְכוֹ.", "תַּמָּן", "אָמְרִין", "אֲפִילוּ", "לִשְׁמוֹעַ", "דִּבְרֵי", "תוֹרָה", "אָסוּר."]

def words : List String := paragraph9 ++ paragraph10
def removeRule (harm protection : Bool) := harm && !protection

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 8).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 0).take 2 = ["רִבִּי", "אָחָא"]) else
  false

theorem textualCase (h p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 12).take 5 = ["בִּיקְשׁוּ", "לַעֲקוֹר", "אֶת", "הַטְּבִילָה", "הַזֹּאת"] ∧
     (words.drop 17).take 3 = ["מִפְּנֵי", "נַשֵּׁי", "הַגָּלִיל"] ∧
     (words.drop 30).take 7 = ["דָּבָר", "שֶׁהוּא", "גוֹדֵר", "אֶת", "יִשְׂרָאֵל", "מִן", "הָעֲבֵירָה"]) ∧
    (h ≠ removeRule h p ↔ h = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

theorem consequence (h p s : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 30).take 7 = ["דָּבָר", "שֶׁהוּא", "גוֹדֵר", "אֶת", "יִשְׂרָאֵל", "מִן", "הָעֲבֵירָה"] ∧
     (words.drop 112).take 8 = ["לֹא", "הִתְקִינוּ", "אֶת", "הַטְּבִילָה", "הַזֹּאת", "אֶלָּא", "מִפְּנֵי", "תַלְמוּד."]) ∧
    (removeRule h p ≠ removeRule h s ↔ h = true ∧ p ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> cases s <;> decide

end Talmud.LeviAndTheProposalToEndImmersion
