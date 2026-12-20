import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2:1:3, 2:1:5. Use the local practice of planting as the time marker in the account attributed to Meir. Include intended planting. The proposed alignment of the two views with the two schools in the preceding discussion is questioned there. Use Shimon’s fixed cutoffs of Passover and Shavuot, assumed ordered and exclusive. The contrast between new sowing and established trees supplies the reason for using different windows. -/
namespace Talmud.MoistureAndTheTwoPloughingDeadlines
open Catalog

def paragraph3 : List String := ["לֹא", "סוֹף", "דָּבָר", "בְּשֶׁיֵּשׁ", "לוֹ", "מִקְשָׁה", "וּמוּדְלָה", "אֶלָּא", "אֲפִילוּ", "מֵאַחַר", "שֶׁבְּנֵי", "אָדָם", "עֲתִידִין", "לִיטַּע", "בַּמִּקְשִׁיּוֹת", "וּבַמִּדְלָעוֹת", "מוּתָּר."]
def paragraph5 : List String := ["מַה", "בֵּין", "שְׂדֵה", "הַלָּבָן", "לִשְׂדֵה", "הָאִילָן.", "שְׂדֵה", "הַלָּבָן", "עַל", "יְדֵי", "שֶׁהוּא", "עָתִיד", "לְזוֹרְעָהּ", "בַּתְּחִילָּה", "צָרִיךְ", "שֶׁתְּהֵא", "הַלֵּיחָה", "קַיֶימֶת", "אֲבָל", "שְׂדֵה", "הָאִילָן", "עַל", "יְדֵי", "שֶׁהִיא", "נְטוּעָה", "מִכְּבָר", "אֵינוֹ", "צָרִיךְ", "שֶׁתְּהֵא", "רוֹב", "הַלֵּיחָה", "קַיֶימֶת."]
def context2s1p2 : List String := ["הלכה:", "עַד", "אֵימָתַי", "חוֹרְשִׁין", "כו׳.", "מָאן", "תַּנָּא", "לֵחָה", "רִבִּי", "מֵאִיר", "הִיא.", "וְרִבִּי", "מֵאִיר", "כְּבֵית", "שַׁמַּאי", "וְרִבִּי", "שִׁמְעוֹן", "כְבֵית", "הִלֵּל.", "וְכֵן", "אֲתִינָן", "מַתְנִיתָא", "רִבִּי", "מֵאִיר", "כְּבֵית", "שַׁמַּאי", "וְרִבִּי", "שִׁמְעוֹן", "כְּבֵית", "הִלֵּל.", "אֶלָּא", "רִבִּי", "מֵאִיר", "כְּמִשְׁנָה", "הָרִאשׁוֹנָה.", "וְרִבִּי", "שִׁמְעוֹן", "כְּמִשְׁנָה", "אֲחַרוֹנָה.", "וְכֵן", "אֲתִינָן", "מַתְנִיתָא", "רִבִּי", "מֵאִיר", "כְּמִשְׁנָה", "הָרִאשׁוֹנָה", "וְרִבִּי", "שִׁמְעוֹן", "כְּמִשְׁנָה", "אֲחַרוֹנָה.", "אֶלָּא", "רִבִּי", "מֵאִיר", "שְׁנָיָיהּ", "מַחְלוֹקֶת", "וְרִבִּי", "שִׁמְעוֹן", "שְׁנָיָיהּ", "כְּדִבְרֵי", "הַכֹּל.", "הֲוֵי", "מָאן", "תַּנָּא", "עַד", "אֵימָתַי", "חוֹרְשִׁין", "שְׂדֵה", "הַלָּבָן", "עֶרֶב", "שְׁבִיעִית", "רִבִּי", "מֵאִיר.", "בְּרַם", "כְּרִבִּי", "שִׁמְעוֹן", "דִּבְרֵי", "הִכֹּל", "עַד", "הָעַצֶּרֶת."]
def context2s1p4 : List String := ["אָמַר", "רִבִּי", "שִׁמְעוֹן", "נָתַתָּ", "תוֹרַת", "כָּל", "אֶחֶד", "וְאֶחָד", "בְּיָדוֹ.", "זֶה", "אוֹמֵר", "כָּלָה", "לֵחָה", "שֶׁלִּי", "וְזֶה", "אוֹמֵר", "לֹא", "כָלָה", "לֵחָה", "שֶׁלִּי.", "אֶלָּא", "בִשְׂדֵה", "הַלָּבָן", "עַד", "הַפֶּסַח", "וּבִשְׂדֵה", "הָאִילָן", "עַד", "הָעַצֶּרֶת."]
def words : List String := paragraph3 ++ paragraph5

def relevant (there planned : Bool) := there || planned
def needsMoisture (newSowing established : Bool) := newSowing && !established

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context2s1p2.drop 5).take 6 = ["מָאן", "תַּנָּא", "לֵחָה", "רִבִּי", "מֵאִיר", "הִיא."]) else
  if p = «house-of-shammai» then decide ((context2s1p2.drop 13).take 2 = ["כְּבֵית", "שַׁמַּאי"]) else
  if p = «shimon-bar-yochai» then decide ((context2s1p4.drop 0).take 3 = ["אָמַר", "רִבִּי", "שִׁמְעוֹן"]) else
  if p = «house-of-hillel» then decide ((context2s1p2.drop 17).take 2 = ["כְבֵית", "הִלֵּל."]) else
  false

theorem plannedCrops (e p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «house-of-shammai» = true ∧
     inPassage «house-of-hillel» = true ∧
     (words.drop 0).take 17 = ["לֹא", "סוֹף", "דָּבָר", "בְּשֶׁיֵּשׁ", "לוֹ", "מִקְשָׁה", "וּמוּדְלָה", "אֶלָּא", "אֲפִילוּ", "מֵאַחַר", "שֶׁבְּנֵי", "אָדָם", "עֲתִידִין", "לִיטַּע", "בַּמִּקְשִׁיּוֹת", "וּבַמִּדְלָעוֹת", "מוּתָּר."]) ∧
    ((relevant e p ≠ e ↔ e = false ∧ p = true) ∧ relevant false true = relevant true false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

theorem differentDeadlines (a b d : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context2s1p4.drop 20).take 9 = ["אֶלָּא", "בִשְׂדֵה", "הַלָּבָן", "עַד", "הַפֶּסַח", "וּבִשְׂדֵה", "הָאִילָן", "עַד", "הָעַצֶּרֶת."] ∧
     (words.drop 23).take 12 = ["שְׂדֵה", "הַלָּבָן", "עַל", "יְדֵי", "שֶׁהוּא", "עָתִיד", "לְזוֹרְעָהּ", "בַּתְּחִילָּה", "צָרִיךְ", "שֶׁתְּהֵא", "הַלֵּיחָה", "קַיֶימֶת"] ∧
     (words.drop 35).take 14 = ["אֲבָל", "שְׂדֵה", "הָאִילָן", "עַל", "יְדֵי", "שֶׁהִיא", "נְטוּעָה", "מִכְּבָר", "אֵינוֹ", "צָרִיךְ", "שֶׁתְּהֵא", "רוֹב", "הַלֵּיחָה", "קַיֶימֶת."]) ∧
    (a ≤ b → (¬(d < a) ∧ d < b ↔ a ≤ d ∧ d < b) ∧ (d < a → d < b) ∧ needsMoisture true false ≠ needsMoisture false true) := by
  refine ⟨by decide, ?_⟩
  simp [needsMoisture] <;> omega

end Talmud.MoistureAndTheTwoPloughingDeadlines
