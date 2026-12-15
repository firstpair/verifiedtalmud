import VerifiedTalmud.Catalog
/-! 1:2:27. The flags mark an event that frees the girl from her father’s power and accepting the a fortiori argument. Puberty signs, which do not free her from her father, free her from her master; so marriage, which frees her from her father, should too. Rebbi Joḥanan answers that he has only the Mishnah, so he does not accept the inference. The flags mark a pierced slave and the analogy of the slave girl to him. “Also your slave girl you shall treat in the same way” compares her to the pierced slave, who goes free at his master’s death. -/
namespace Talmud.ReishLakishOnTheSlaveGirlAndBarPedaiah
open Catalog

def words : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "אָמָה", "הָעִבְרִיָיה", "יוֹצְאָה", "בְנִישּׂוּאִים", "מִקַּל", "וָחוֹמֶר.", "מָה", "אִם", "הַסֵּימָנִין", "שֶׁאֵינָן", "מוֹצִיאִין", "אוֹתָהּ", "מֵרְשׁוּת", "הָאָב", "הֲרֵי", "הֵן", "מוֹצִיאִין", "אוֹתָהּ", "מֵרְשׁוּת", "הָאָדוֹן.", "נִישּׂוּאִין", "שֶׁהֵן", "מוֹצִיאִין", "מֵרְשׁוּת", "הָאָב", "אֵינוֹ", "דִין", "שֶׁיּוֹצִיאוּ", "אוֹתָהּ", "מֵרְשׁוּת", "הָאָדוֹן.", "אָמַר", "לֵיהּ.", "אֲנִי", "אֵין", "לִי", "אֶלָּא", "שֶׁלְּמִשְׁנָה.", "יְתֵירָה", "עָלָיו", "אָמָה", "הָעִבְרִיָיה.", "שֶׁהִיא", "קוֹנָה", "אֶת", "עַצְמָהּ", "בַּסֵּימָנִין.", "בַּר", "פְּדָיָיה", "אָמַר.", "אָמָה", "הָעִבְרִיָיה", "יוֹצְאָה", "בְּמִיתַת", "רַבָּהּ.", "מַה", "טַעֲמָא.", "וְאַף", "לַאֲמָתְךָ", "תַּעֲשֶׂה", "כֵּן", "וּכְתִיב", "וְהָיָה", "לְךָ", "עֶבֶד", "עוֹלָם.", "הִקִּישׁ", "אָמָה", "עִבְרִיָיה", "לַנִּרְצָע.", "מַה", "הַנִּרְצָע", "יוֹצֵא", "בְּמִיתַת", "רַבּוֹ.", "אַף", "אָמָה", "עִבְרִיָּה", "יוֹצְאָה", "בְּמִיתַת", "רַבָּהּ.", "וְאַתְיָיא", "דְּבַר", "פְּדָיָיה", "כְּהָדֵין", "תַּנָּיָיא", "דְתַנֵּי.", "עֶבֶד", "עִבְרִי", "עוֹבֵד", "אֶת", "הַבֵּן", "וְאֵינוֹ", "עוֹבֵד", "אֶת", "הַבַּת.", "אָמָה", "הָעִבְרִיָה", "עוֹבֶדֶת", "אֶת", "הַבַּת", "וְאֵינָהּ", "עוֹבֶדֶת", "אֶת", "הַבֵּן.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "בֵּין", "עִבְרִיָּה", "בֵּין", "עִבְרִי", "אֵינָן", "עוֹבְדִין", "לֹא", "אֶת", "הַבֵּן", "וְלֹא", "אֶת", "הַבַּת.", "מַה", "מְקַיֵים", "הָדֵין", "תַּנָּיָיה", "וְאַף", "לַאֲמָתְךָ", "תַּעֲשֶׂה", "כֵּן.", "פָּתַר", "לָהּ", "בְּהַעֲנָק.", "דְּתַנֵּי.", "אֵילּוּ", "שֶׁמַּעֲנִיקִין", "לָהֶם.", "הַיּוֹצֵא", "בַּשָּׁנִים", "וּבַיּוֹבֵל", "וְאָמָה", "הָעִבְרִיָּה", "שֶׁהִיא", "קוֹנָה", "אֶת", "עַצְמָהּ", "בַּסֵּימָנִין.", "אֲבָל", "הַיּוֹצֵא", "בְּגֵירָעוֹן", "כֶּסֶף", "וּבְמִיתַת", "הָאָדוֹן", "אֵין", "מַעֲנִיקִין", "לָהֶן."]

abbrev freesFromMaster (freesFromFather acceptsInference : Bool) := freesFromFather && acceptsInference
abbrev leavesAtMastersDeath (pierced analogized : Bool) := pierced || analogized

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «bar-pedaiah» then decide ((words.drop 55).take 2 = ["בַּר", "פְּדָיָיה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-pedaiah» = true ∧
     (words.drop 28).take 8 = ["נִישּׂוּאִין", "שֶׁהֵן", "מוֹצִיאִין", "מֵרְשׁוּת", "הָאָב", "אֵינוֹ", "דִין", "שֶׁיּוֹצִיאוּ"]) ∧
    (freesFromMaster true true = true ∧ freesFromMaster f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-pedaiah» = true ∧
     (words.drop 74).take 3 = ["הִקִּישׁ", "אָמָה", "עִבְרִיָיה"]) ∧
    (leavesAtMastersDeath false true = true ∧ leavesAtMastersDeath false false = false ∧ leavesAtMastersDeath true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ReishLakishOnTheSlaveGirlAndBarPedaiah
