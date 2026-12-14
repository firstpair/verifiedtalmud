import VerifiedTalmud.Catalog
/-! 2:2:7–8. The flags stand for the two alternatives offered: that Rav disagrees with Rabbi Shimon ben Elazar, or that the block in the baraita is repulsive. A maneh is one hundred, and the Jew offers the gentile goods for two hundred. -/
namespace Talmud.PlasteredLeavenAndGift
open Catalog

def paragraph7 : List String := ["רַב", "אָמַר.", "הַטָּח", "בֵּיתוֹ", "חָמֵץ", "צָרִיךְ", "לְבָעֵר.", "תַּנֵּי.", "אָמַר", "רִבִּי", "שִׂמְעוֹן", "בֶּן", "אֶלְעָזָר.", "בָּצֵק", "שֶׁעֲשָׂאוֹ", "כּוּפָת", "בָּטֵל.", "פָּתַר", "לָהּ.", "אוֹ", "חֲלוּקִין", "עַל", "רִבִּי", "שִׂמְעוֹן", "בֶּן", "אֶלְעָזָר.", "אוֹ", "אָהֵן", "כּוּפָת", "מָאִיס", "הִיא."]
def paragraph8 : List String := ["יִשְׂרָאֶל", "וְגוֹי", "שֶׁהָיוּ", "בָאִין", "בִּסְפִינָה", "וְחָמֵץ", "בְּיַד", "יִשְׂרָאֵל.", "הֲרֵי", "זֶה", "מוֹכְרוֹ", "לְגוֹי", "אוֹ", "נוֹתְנוֹ", "לוֹ", "מַתָּנָה.", "וְחוֹזֵר", "וְלוֹקְחוֹ", "מִמֶּנּוּ", "לְאַחַר", "הַפֶּסַח.", "וּבִלְבַד", "שֶׁיִּתְּנוֹ", "לוֹ", "מַתָּנָה", "גְמוּרָה.", "אוֹמֵר", "הוּא", "יִשְׂרָאֵל", "לְגוֹי.", "עַד", "שֶׁאַתְּ", "לוֹקֵחַ", "בִּמְנָה.", "בּוֹא", "וְקַח", "לָךְ", "בְמָאתַיִם.", "עַד", "שֶׁאַתְּ", "לוֹקֵחַ", "לָךְ", "מִגּוֹי.", "בּוֹא", "וְקַח", "לָךְ", "מִיִּשְׂרָאֵל.", "שֶׁמָּא", "אֶצְטָרֵךְ", "וְאֶקַּח", "מִמָּךְ", "אַחַר", "הַפֶּסַח."]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רַב", "אָמַר."]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 10).take 3 = ["שִׂמְעוֹן", "בֶּן", "אֶלְעָזָר."]) else
  false

theorem textualCase (d r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 19).take 7 = ["אוֹ", "חֲלוּקִין", "עַל", "רִבִּי", "שִׂמְעוֹן", "בֶּן", "אֶלְעָזָר."] ∧
     (words.drop 26).take 5 = ["אוֹ", "אָהֵן", "כּוּפָת", "מָאִיס", "הִיא."]) ∧
    ((d || r) = false ↔ (d = false ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence (m t : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 61).take 4 = ["עַד", "שֶׁאַתְּ", "לוֹקֵחַ", "בִּמְנָה."] ∧
     (words.drop 65).take 4 = ["בּוֹא", "וְקַח", "לָךְ", "בְמָאתַיִם."]) ∧
    (m = 100 → t = 200 → t = 2 * m ∧ m < t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PlasteredLeavenAndGift
