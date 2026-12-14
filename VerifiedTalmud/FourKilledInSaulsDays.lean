import VerifiedTalmud.Catalog
/-! 1:1:47–48. Doeg spoke, Saul accepted, Aḥimelekh was spoken of; Abner is the fourth. Reason 1 (Rabbi Yehoshua ben Levi) is making sport of the young men’s blood; reason 2 (Rabbi Shimon ben Lakish) is putting his own name before David’s. The first flag marks coals extinguished on the outside, the second the “broom coals” of slander, which keep burning within. -/
namespace Talmud.FourKilledInSaulsDays
open Catalog

def paragraph47 : List String := ["וְלָמָּה", "קוֹרֵא", "אוֹתוֹ", "שְׁלִישִׁי", "שֶׁהוּא", "הוֹרֵג", "שְׁלֹשָׁה", "הָאוֹמְרוֹ", "וְהַמְקַבְּלוֹ", "וְזֶה", "שֶׁנֶּאֱמַר", "עָלָיו.", "וּבִימֵי", "שָׁאוּל", "נֶהֶרְגּוּ", "אַרְבָּעָה", "דּוֹאֵג", "שֶׁאָמְרוֹ", "שָׁאוּל", "שֶׁקִּיבְּלוֹ", "אֲחִימֵלֵךְ", "שֶׁנֶּאֱמַר", "עָלָיו", "וְאַבְנֵר.", "אַבְנֵר", "לָמָּה", "נֶהֱרַג.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "וְרַבָּנִין.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר", "עַל", "שֶׁעָשָׂה", "דָמָן", "שֶׁל", "נְעָרִים", "שְׂחוֹק", "שֶׁנֶּאֱמַר", "יָקוּמוּ", "נָא", "הַנְּעָרִים", "וְיִשְׂחֲקוּ", "לְפָנֵינוּ", "וַיֹּאמֶר", "אַבְנֵר", "יָקוּמוּ.", "וְרֵישׁ", "לָקִישׁ", "עַל", "שֶׁהִקְדִּים", "שְׁמוֹ", "לִשְׁמוֹ", "שֶׁל", "דָּוִד", "הַהוּא", "דִכְתִיב", "וַיִּשְׁלַח", "אַבְנֵר", "מַלְאָכִים", "אֶל", "דָּוִד", "תַּחְתָּיו", "לֵאמֹר", "לְמִי", "הָאָרֶץ.", "כָּתַב", "מִן", "אַבְנֵר", "לְדָוִד.", "וְרַבָּנִין", "אָמְרִין", "עַל", "שֶׁלֹּא", "הִנִּיחַ", "לְשָׁאוּל", "לְהִתְפַּיֵיס", "מִן", "דָּוִד.", "הַהוּא", "דִּכְתִיב", "וְאָבִי", "רְאֵה", "גַּם", "רְאֵה", "אֶת", "כְּנַף", "מְעִילְךָ", "בְיָדִי.", "אֵמַר", "לֵיהּ", "מַה", "אַתְּ", "בְּעִי", "מִן", "גוּלְגְלוֹי", "דְּהַדֵּין", "בְּסִירָה", "הוּעֲרָת.", "וְכֵיוָן", "שֶׁבָּאוּ", "לְמַעֲגַל", "אָמַר", "לֵיהּ", "הֲלֹא", "תַעֲנֶה", "אַבְנֵר.", "גַּבֵּי", "כָּנָף", "אָמְרָת", "בְּסִירָה", "הוּעֲרָת", "חֲנִית", "וְצַפַּחַת", "בְּסִירָה", "הוּעֲרוּ.", "וְיֵשׁ", "אוֹמְרִים", "עַל", "יְדֵי", "שֶׁהָיְתָה", "סִפֵּיקָה", "בְיָדוֹ", "לִמְחוֹת", "בְּנוֹב", "עִיר", "הַכֹּהֲנִים", "וְלֹא", "מִיחֶה."]
def paragraph48 : List String := ["חִיצֵּי", "גִבּוֹר", "שְׁנוּנִים", "עִם", "גַחֲלֵי", "רְתָמִים.", "כָּל", "כְּלֵי", "זַיִין", "מַכִּין", "בִּמְקוֹמָן.", "וְזֶה", "מַכֶּה", "מֵרָחוֹק.", "כָּל", "הַגְּחָלִים", "כָּבוּ", "מִבְּחוּץ", "כָּבוּ", "מִבִּפְנִים.", "וְאֵילּוּ", "אַף", "עַל", "פִּי", "שֶׁכָּבוּ", "מִבְּחוּץ", "לֹא", "כָּבוּ", "מִבִּפְנִים.", "מַעֲשֶׂה", "בְּאֶחָד", "שֶׁהִנִּיחַ", "גְּחָלִים", "בּוֹעֲרוֹת", "בְּחָג", "וּבָא", "וּמְצָאָן", "בּוֹעֲרוֹת", "בְּפֶסַח."]

def words : List String := paragraph47 ++ paragraph48
abbrev killedBySlander (p : Person) : Bool := if p = «doeg» then true else if p = «king-saul» then true else if p = «ahimelech» then true else if p = «abner» then true else false
abbrev reasonFor (p : Person) : Nat := if p = «rabbi-yehoshua-b-levi» then 1 else if p = «rabbi-shimon-b-lakish» then 2 else 0
abbrev stillBurns (outerExtinguished slanderCoal : Bool) := !outerExtinguished || slanderCoal

def inPassage (p : Person) : Bool :=
  if p = «doeg» then decide ((words.drop 16).take 2 = ["דּוֹאֵג", "שֶׁאָמְרוֹ"]) else
  if p = «king-saul» then decide ((words.drop 18).take 2 = ["שָׁאוּל", "שֶׁקִּיבְּלוֹ"]) else
  if p = «ahimelech» then decide ((words.drop 20).take 2 = ["אֲחִימֵלֵךְ", "שֶׁנֶּאֱמַר"]) else
  if p = «abner» then decide ((words.drop 23).take 2 = ["וְאַבְנֵר.", "אַבְנֵר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 36).take 5 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 56).take 3 = ["וְרֵישׁ", "לָקִישׁ", "עַל"]) else
  if p = «king-david» then decide ((words.drop 69).take 3 = ["אֶל", "דָּוִד", "תַּחְתָּיו"]) else
  false

theorem textualCase  :
    (inPassage «doeg» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «ahimelech» = true ∧
     inPassage «abner» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 12).take 12 = ["וּבִימֵי", "שָׁאוּל", "נֶהֶרְגּוּ", "אַרְבָּעָה", "דּוֹאֵג", "שֶׁאָמְרוֹ", "שָׁאוּל", "שֶׁקִּיבְּלוֹ", "אֲחִימֵלֵךְ", "שֶׁנֶּאֱמַר", "עָלָיו", "וְאַבְנֵר."]) ∧
    (killedBySlander «doeg» = true ∧ killedBySlander «king-saul» = true ∧ killedBySlander «ahimelech» = true ∧ killedBySlander «abner» = true ∧ reasonFor «rabbi-yehoshua-b-levi» = 1 ∧ reasonFor «rabbi-shimon-b-lakish» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «doeg» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «ahimelech» = true ∧
     inPassage «abner» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 158).take 8 = ["וְאֵילּוּ", "אַף", "עַל", "פִּי", "שֶׁכָּבוּ", "מִבְּחוּץ", "לֹא", "כָּבוּ"]) ∧
    (stillBurns true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FourKilledInSaulsDays
