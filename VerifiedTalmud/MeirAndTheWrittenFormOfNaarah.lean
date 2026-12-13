import VerifiedTalmud.Catalog
/-! 7:11:4. The contrast between the shorter written form and the full form rests on one final letter. Appending it to the shorter form recovers the full one. The reply transmitted in the name of Reish Lakish invokes one fully spelled instance. Wherever it occurs in the list, it is a counterexample to a claim that every occurrence has the short form. -/
namespace Talmud.MeirAndTheWrittenFormOfNaarah
open Catalog

def words : List String := ["הַבָּא", "עַל", "נַעֲרָה", "הַמְאוֹרָסָה.", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "דְּרִבִּי", "מֵאִיר", "הִיא.", "בְּרַם", "לָרַבָּנִין", "אֲפִילוּ", "קְטַנָּה.", "מַה", "טַעֲמָא", "דְּרִבִּי", "מֵאִיר.", "נַעַר", "חָסֵר", "אָמוּר", "בַּפָּרָשָׁה.", "מַה", "מְקַיְימִין", "רַבָּנִן", "נַעַר.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רֵישׁ", "לָקִישׁ.", "נַעֲרָה", "אַחַת", "שְׁלֵימָה", "אֲמוּרָה", "בַפָּרָשָׁה", "וְלִימְּדָה", "עַל", "כָּל", "הַפָּרָשָׁה", "כוּלָּהּ", "שֶׁהִיא", "גְדוֹלָה.", "מְתִיב", "רִבִּי", "מֵאִיר", "לָרַבָּנִין.", "הֲרֵי", "הַמּוֹצִיא", "שֵׁם", "רַע", "הֲרֵי", "אֵין", "כָּתוּב", "בּוֹ", "אֶלָּא", "נַעַר", "וְהִיא", "גְדוֹלָה.", "שֶׁאֵין", "קְטַנָּה", "נִסְקֶלֶת.", "מָה", "עַבְדִּין", "לָהּ", "רַבָּנִין.", "אָמַר", "רִבִּי", "אָבִין.", "תִּיפְתָּר", "שֶׁבָּא", "עָלֶיהָ", "דֶּרֶךְ", "זִכְרוּת.", "רִבִּי", "יַעֲקֹב", "בַּר", "אַבָּא", "בְּעָא", "קוֹמֵי", "רַב.", "הַבָּא", "עַל", "הַקְּטַנָּה", "מָהוּ.", "אָמַר", "לֵיהּ.", "בִּסְקִילָה.", "הַבָּא", "עַל", "הַבּוֹגֶרֶת", "מָהוּ.", "אָמַר", "לֵיהּ.", "אֲנִי", "אֶקְרָא", "נַעֲרָה", "וְלֹא", "בוֹגֶרֶת.", "וּקְרָא", "נַעֲרָה", "וְלֹא", "קְטַנָּה.", "וְלֵית", "אַתְּ", "מוֹדֶה", "לִי", "שֶׁהִיא", "בִקְנָס.", "אָמַר", "לֵיהּ.", "תַּחַת", "אֲשֶׁר", "עִינָּהּ.", "לְרַבּוֹת", "אֶת", "הַקְטַנָּה", "לִקְנָס.", "וּקְרָא", "תַּחַת", "אֲשֶׁר", "עִינָּהּ.", "לְרַבּוֹת", "אֶת", "הַבּוֹגֶרֶת", "בִּקְנָס.", "אָמַר", "רַב.", "אַף", "עַל", "גַּב", "דְּנִצְחִי", "רִבִּי", "יַעֲקֹב", "בַּר", "אַבָּא", "בְדִינָא", "הֲלָכָה", "הַבָּא", "עַל", "הַקְּטַנָּה", "בִּסְקִילָה", "וְהִיא", "פְטוּרָה.", "רִבִּי", "אָבוּן", "בְּשֵׁם", "רִבִּי", "שְׁמוּאֵל.", "וְלָמָּה", "לֹא", "פָתַר", "לֵיהּ", "מִן", "הָדָא.", "וּמֵת", "הָאִישׁ", "אֲשֶׁר", "שָׁכַב", "עִמָּהּ", "לְבַדּוֹ.", "וְכִי", "אֵין", "אָנוּ", "יוֹדְעִין", "שֶׁאֵין", "לַנַּעֲרָה", "חֵט", "מָוֶת.", "וּמַה", "תַלְמוּד", "לוֹמַר", "וְלַנַּעֲר", "לֹא", "תַעֲשֶׂה", "דָבָר", "אֵין", "לַנַּעֲרָה", "חֵטְא", "מָוֶת.", "אֶלָּא", "מִיכָּן", "הַבָּא", "עַל", "הַקְּטַנָּה", "בִּסְקִילָה", "וְהִיא", "פְטוּרָה."]

def occurrence (full : Bool) := if full then "נערה" else "נער"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 2 = ["דְּרִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 36).take 2 = ["רֵישׁ", "לָקִישׁ."]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 21).take 8 = ["מַה", "טַעֲמָא", "דְּרִבִּי", "מֵאִיר.", "נַעַר", "חָסֵר", "אָמוּר", "בַּפָּרָשָׁה."] ∧
     (words.drop 38).take 5 = ["נַעֲרָה", "אַחַת", "שְׁלֵימָה", "אֲמוּרָה", "בַפָּרָשָׁה"]) ∧
    (occurrence f = "נער" ++ (if f then "ה" else "")) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (forms : List String) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 25).take 4 = ["נַעַר", "חָסֵר", "אָמוּר", "בַּפָּרָשָׁה."] ∧
     (words.drop 38).take 12 = ["נַעֲרָה", "אַחַת", "שְׁלֵימָה", "אֲמוּרָה", "בַפָּרָשָׁה", "וְלִימְּדָה", "עַל", "כָּל", "הַפָּרָשָׁה", "כוּלָּהּ", "שֶׁהִיא", "גְדוֹלָה."]) ∧
    (occurrence true ∈ forms → ¬ (∀ word ∈ forms, word = occurrence false)) := by
  refine ⟨by decide, ?_⟩
  intro found uniform
  have bad := uniform _ found
  exact (by decide : occurrence true ≠ occurrence false) bad

end Talmud.MeirAndTheWrittenFormOfNaarah
