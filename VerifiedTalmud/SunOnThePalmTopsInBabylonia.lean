import VerifiedTalmud.Catalog
/-! 4:1:20–21. The flags mark the sun on the palm tops and that the land lies low; Rebbi Yoḥanan calls Babylonia the deep. In such low land the sun on the palm tops still means day. Times are in quarter hours of the day. Rebbi Yehudah’s limit is half of Minḥah, eleven hours less a quarter (4:1:17); the rabbis’ limit is evening. Every time within the first limit is within the second, but not the reverse. -/
namespace Talmud.SunOnThePalmTopsInBabylonia
open Catalog

def paragraph20 : List String := ["אַחוּי", "דְּאִימֵּיהּ", "דְּרִבִּי", "אָדָא", "הֲוָה", "מְצַיֵּיץ", "גּוּלְתֵיהּ", "דְּרַב", "בְּצוֹמָא", "רַבָּא.", "אֲמַר", "לֵיהּ", "כַּד", "תִּיחְמִי", "שִׁימְשָׁא", "בְּרֵישׁ", "דִּיקְלֵי", "תִּיהַב", "לִי", "גוּלְתִי", "דְּנַצְלֵי", "דְּמִנְחָתָא.", "וְשִׁמְשָׁא", "בְּרֵישׁ", "דִּיקְלֵי", "תַּמָּן", "אַיְמָמָא", "הוּא.", "הכא", "דָּמַר", "רִבִי", "יוֹחָנָן", "הָאוֹמֵר", "לְצוּלָה", "חֳרָבִי", "זוּ", "בָּבֵל", "שֶׁהִיא", "זוּטוֹ", "שֶׁל", "עוֹלָם.", "אָמַר", "רִבִּי", "יוֹחָנָן", "לָמָּה", "נִקְרָא", "שְׁמָהּ", "צוּלָה", "שֶׁשָׁם", "צָלְלוּ", "מֵיתֵי", "דּוֹר", "הַמַּבּוּל.", "גַּם", "בְּבָבֶל", "לִנְפּוֹל", "חַלְלֵי", "יִשְׂרָאֵל", "גַּם", "בְּבָבֶל", "נָפְלוּ", "חַלְלֵי", "כָל", "הָאָרֶץ.", "כְּתִיב", "וַיִּמְצְאוּ", "בִקְעָה", "בְּאֶרֶץ", "שִׁנְעָר", "וַיֵּשְׁבוּ", "שָׁם.", "אָמַר", "רֵישׁ", "לָקִישׁ", "לָמָּה", "נִקְרָא", "שְׁמָהּ", "שִׁנְעָר", "שֶׁשָׁם", "נִנְעֲרוּ", "מֵיתֵי", "דּוֹר", "הַמַּבּוּל.", "דָּבָר", "אַחֵר", "שֶׁהֵם", "מֵתִים", "בְּתַשְׁנוּק", "בְּלֹא", "נֵר", "בְּלֹא", "מֶרְחָץ.", "דָּבָר", "אַחֵר", "שִׁנְעָר", "שֶׁהֵן", "מְנוּעֲרִין", "מִן", "הַמִּצְוֹת", "בְּלֹא", "תְרוּמָה", "וּבְלֹא", "מַעֲשֵׂר.", "דָּבָר", "אַחֵר", "שִׁנְעָר", "שֶׁשָּׂרֶיהָ", "מֵתִים", "נְעָרִים.", "דָּבָר", "אַחֵר", "שִׁנְעָר", "שֶׁהֶעֱמִידָה", "שׂוֹנֵא", "וָעָר", "לְהַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "וְאֵי", "זֶה", "זֶה", "נְבוּכַדְנֶצַּר", "הָרָשָׁע."]
def paragraph21 : List String := ["רַב", "כְּרִבִּי", "יוּדָה.", "אִין", "תַּעַבְדִּינֵיהּ", "כְּרַבָּנָן", "לֵית", "רִבִּי", "יוּדָה", "מוֹדֵי.", "אִין", "תַּעַבְדִּינֵיהּ", "כְּרִבִּי", "יוּדָה", "אוֹף", "רַבָּנָן", "מוֹדוּ."]

def words : List String := paragraph20 ++ paragraph21
abbrev daytimeThere (sunOnPalms lowLand : Bool) : Bool := sunOnPalms && lowLand
abbrev plag : Nat := 4 * 11 - 1
abbrev evening : Nat := 4 * 12

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 123).take 3 = ["רַב", "כְּרִבִּי", "יוּדָה."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 3 = ["דָּמַר", "רִבִי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 71).take 4 = ["אָמַר", "רֵישׁ", "לָקִישׁ", "לָמָּה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 135).take 3 = ["כְּרִבִּי", "יוּדָה", "אוֹף"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 6 = ["וְשִׁמְשָׁא", "בְּרֵישׁ", "דִּיקְלֵי", "תַּמָּן", "אַיְמָמָא", "הוּא."]) ∧
    (daytimeThere s l = true ↔ s = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (t : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 133).take 7 = ["אִין", "תַּעַבְדִּינֵיהּ", "כְּרִבִּי", "יוּדָה", "אוֹף", "רַבָּנָן", "מוֹדוּ."]) ∧
    ((t ≤ plag → t ≤ evening) ∧ (plag < 45 ∧ 45 ≤ evening)) := by
  refine ⟨by decide, ?_⟩
  unfold plag evening
  omega

end Talmud.SunOnThePalmTopsInBabylonia
