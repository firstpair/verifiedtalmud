import VerifiedTalmud.Catalog
/-! 1:1:10. The flags mark intending to carry in front and the load ending up behind. Only that combination exempts; the one who intends behind is liable, though a karmelit must have formed between him and the wall. The flags mark professional porters and a load carried on the back. Porters carry so, which makes it a usual way. Rebbi Yose is taken as rabbi-yose-b-zevida by the project’s assumed identification of the Jerusalem Talmud’s Rebbi Yose; Rebbi Mana, the respondent, has two catalog entries and is not linked. -/
namespace Talmud.CarryingBehindThroughKarmelit
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "הַמּוֹצִיא", "מֵרְשׁוּת", "הָיָּחִיד", "לִרְשׁוֹת", "הָרַבִּים", "דֶּרֶךְ", "כַּרְמְלִית", "חַיָיב", "מִן", "הַמּוֹצִיא", "לַאֳחָרָיו.", "מִן", "הָדָא.", "הַמִּתְכַּוֵּין", "לְהוֹצִיא", "לְפָנָיו", "וּבָא", "לוֹ", "לַאֲחַרָיו", "פָּטוּר.", "לַאֲחַרָיו", "וּבָא", "לוֹ", "לְפָנָיו", "חַיְָָיב.", "וְאֶיפְשַׁר", "שֶׁלֹּא", "יֵעָשֶׂה", "בֵינוֹ", "לְבֵין", "הַכּוֹתֵל", "כַּרְמְלִית.", "אָמַר", "רִבִּי", "יוֹסֵי.", "תִּיפְתָּר", "שֶׁהָיוּ", "פָנָיו", "הֲפוּכוֹת", "לַכּוֹתֶל", "וּמַשּׂוֹאוֹ", "לְאַחֲרָיו", "וּבְכָךְ", "יָצָא", "מַשּׂוֹאוֹ", "תְחִילָּה.", "רִבִּי", "חִיָיה", "בַּר", "אַבָּא", "בְעָא", "קוֹמֵי", "רִבִּי", "מָנָא.", "וְזוֹ", "לֹא", "דֶּרֶךְ", "הוֹצָאָה", "הִיא.", "אָמַר", "לֵיהּ.", "שֶׁכֵּן", "כַּתָּפַיָיא", "אוּמְנַיָּא", "עָבְדִין", "כֵּן.", "וֵיידָא", "אָמְרָה", "דָא.", "דָּמַר", "רִבִּי", "אָחָא", "רִבִּי", "מַיְישָׁא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הַמּוֹצִיא", "אוֹכְלִים", "וּנְתָנָן", "עַל", "הָאַסְקוּפָּה.", "וְהָא", "אַסְקוּפָּה", "לָאו", "כַּרְמְלִית", "הִיא.", "וּבְאִישׁ", "לְרִבִּי", "יוֹסֵי", "דְלָא", "אָמְרָהּ", "מִן", "גַּרְמֵיהּ."]

abbrev liableCarry (intendedFront cameBehind : Bool) : Bool := !(intendedFront && cameBehind)
abbrev usualWay (professionalPorters loadOnBack : Bool) : Bool := professionalPorters || !loadOnBack

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["אָמַר", "רִבִּי", "יוֹחָנָן.", "הַמּוֹצִיא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 35).take 4 = ["אָמַר", "רִבִּי", "יוֹסֵי.", "תִּיפְתָּר"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 49).take 5 = ["רִבִּי", "חִיָיה", "בַּר", "אַבָּא", "בְעָא"]) else
  false

theorem textualCase (f b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 16).take 12 = ["הַמִּתְכַּוֵּין", "לְהוֹצִיא", "לְפָנָיו", "וּבָא", "לוֹ", "לַאֲחַרָיו", "פָּטוּר.", "לַאֲחַרָיו", "וּבָא", "לוֹ", "לְפָנָיו", "חַיְָָיב."]) ∧
    (liableCarry f b = false ↔ f = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 57).take 12 = ["וְזוֹ", "לֹא", "דֶּרֶךְ", "הוֹצָאָה", "הִיא.", "אָמַר", "לֵיהּ.", "שֶׁכֵּן", "כַּתָּפַיָיא", "אוּמְנַיָּא", "עָבְדִין", "כֵּן."]) ∧
    (usualWay true l = true ∧ (usualWay false l = true ↔ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.CarryingBehindThroughKarmelit
