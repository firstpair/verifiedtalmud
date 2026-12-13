import VerifiedTalmud.Catalog
/-! 1:1:15. In the discussion that cites Rabbi Hoshaya, distinguish requiring one’s own produce from excluding someone else’s. Without delegated authority and with mutually exclusive ownership, only ownerless produce distinguishes these tests. Rabbi Idi counts the treasurer as an owner, while Rabbi Yose puts him on the same footing as any outsider. For property not personally owned and with no other private claimant, granting representative authority makes the two tests agree exactly when that authority is operative. -/
namespace Talmud.HoshayaAndTheTreasurersStanding
open Catalog

def words : List String := ["אַתֶּם", "פְּרָט", "לְתוֹרֵם", "אֶת", "שֶׁאֵינוֹ", "שֶׁלּוֹ.", "מָה", "אַתְּ", "עֲבִיד", "לֵיהּ", "בְּתוֹרֵם", "אֶת", "שֶׁאֵינוֹ", "שֶׁלּוֹ", "אוֹ", "בְּתוֹרֵם", "אֶת", "שֶׁל", "חֲבֵירוֹ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא", "הִבְקִיר", "כְּרִיּוֹ", "וּמִירְחוֹ", "וְחָזַר", "וְזָכָה", "בוֹ", "אִין", "תַּעַבְדִּינֵיהּ", "כְּתוֹרֵם", "אֶת", "שֶׁאֵינוֹ", "שֶׁלּוֹ", "אֵין", "תְּרוּמָתוֹ", "תְרוּמָה.", "וְאִין", "תַּעַבְדִּינֵיהּ", "כְּתוֹרֵם", "אֶת", "שֶׁל", "חֲבֵירוֹ", "תְּרוּמָתוֹ", "תְרוּמָה.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא", "גָּנַב", "תְּרוּמַת", "הֶקְדֵּשׁ", "וַאֲכָלָהּ", "מְשַׁלֵּם", "שְׁנֵי", "חוֹמֵשִׁין", "וְקֶרֶן", "שֶׁאֵין", "בְהֶקְדֵּשׁ", "תַּשְׁלוּמֵי", "כֶפֶל.", "מָנוֹ", "תוֹרֵם", "לֹא", "גִיזְבָּר", "הֲרֵי", "הוּא", "כְּתוֹרֵם", "אֶת", "שֶׁאֵינוֹ", "שֶׁלּוֹ", "וְאַתְּ", "אָמַר", "תְּרוּמָתוֹ", "תְרוּמָה.", "הֲוֵי", "לֵית", "טַעֲמָא", "דְּלֹא", "כְּתוֹרֵם", "אֶת", "שֶׁל", "חֲבֵירוֹ.", "אוֹ", "נֹאמַר", "מָאן", "הוּא", "תוֹרֵם", "בַּר", "לֵוִי", "שֶׁהִקְדִּישׁ", "תְּרוּמָה", "וְהָתַנֵּי", "רִבִּי", "הוֹשַׁעְיָא", "אֶחָד", "הַמַּקְדִּישׁ", "טִיבְלוֹ", "וְאֶחָד", "הַמַּקְדִּישׁ", "תְּרוּמָתוֹ.", "אָמַר", "רִבִּי", "אִידִי", "גִּיזְבָּר", "כְּמָאן", "דְּאִינּוּן", "בַּעֲלִין.", "וּדְלֹא", "כְרִבִּי", "יוֹסֵי.", "דְּרִבִּי", "יוֹסֵי", "אָמַר", "הוּא", "הַגִּיזְבָּר", "הוּא", "אַחֵר."]

def ownTest (mine proxy : Bool) := mine || proxy
def rivalTest (another : Bool) := !another

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 92).take 2 = ["רִבִּי", "הוֹשַׁעְיָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 108).take 2 = ["כְרִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (mine another : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 22).take 6 = ["הִבְקִיר", "כְּרִיּוֹ", "וּמִירְחוֹ", "וְחָזַר", "וְזָכָה", "בוֹ"] ∧
     (words.drop 34).take 3 = ["אֵין", "תְּרוּמָתוֹ", "תְרוּמָה."] ∧
     (words.drop 42).take 3 = ["חֲבֵירוֹ", "תְּרוּמָתוֹ", "תְרוּמָה."]) ∧
    ((mine && another) = false → (ownTest mine false ≠ rivalTest another ↔ mine = false ∧ another = false)) := by
  refine ⟨by decide, ?_⟩
  cases mine <;> cases another <;> decide

theorem consequence (authority : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 103).take 4 = ["גִּיזְבָּר", "כְּמָאן", "דְּאִינּוּן", "בַּעֲלִין."] ∧
     (words.drop 110).take 7 = ["דְּרִבִּי", "יוֹסֵי", "אָמַר", "הוּא", "הַגִּיזְבָּר", "הוּא", "אַחֵר."]) ∧
    (ownTest false authority = rivalTest false ↔ authority = true) := by
  refine ⟨by decide, ?_⟩
  cases authority <;> decide

end Talmud.HoshayaAndTheTreasurersStanding
