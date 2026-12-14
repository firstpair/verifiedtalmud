import VerifiedTalmud.Catalog
/-! 10:2:24. Asked where he was going, he answered and added that only the Holy One revives the dead: he spoke against Elisha’s instruction and did not believe in his task. Flags: kept silence; believed. Even had the boy only been asleep he would not have woken by your hand; Geḥazi had not kept the silence he was told to keep. -/
namespace Talmud.GehaziDeniedTheResurrection
open Catalog

def words : List String := ["וְלֹא", "הָיָה", "מוֹדֶה", "בִתְחִיַית", "הַמֵּתִים.", "אַתְּ", "מוֹצֵא", "בְּשָׁעָה", "שֶׁבָּא", "אֱלִישָׁע", "לְהַחֲיּוֹת", "אֶת", "בְּנָהּ", "שֶׁלַּשׁוּנָמִית", "אָמַר", "לוֹ", "קַח", "מִשְׁעַנְתִּי", "בְיָדְךָ", "וָלֵךְ", "כִּי", "תִמְצָא", "אִישׁ", "לֹא", "תְבָרֲכֶנּוּ", "וְכִי", "יְבָרֶכְךָ", "אִישׁ", "לֹא", "תַעֲנֶנּוּ.", "וְהוּא", "לָא", "עֲבַד", "כֵּן", "אֶלָּא", "כַד", "פְּגַע", "בַּר", "נַשׁ", "בֵּיהּ", "וַאֲמַר", "לֵיהּ.", "מֵאַיִין", "וּלְאַיִין", "גֵּיחֲזִי.", "ווּ", "אֲמַר", "לֵיהּ.", "אֲנָא", "אֲזִיל", "מְחַיֶּה", "מֵתִים.", "ווּ", "אֲמַר", "לֵיהּ.", "לֵית", "דִּמְחַיֶּה", "מֵתִים", "אֶלָּא", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא.", "דִּכְתִיב", "בֵּיהּ", "יְי", "מֵמִית", "וּמְחַיֶּה", "מוֹרִיד", "שְׁאוֹל", "וַיָּעַל.", "אֲזַל", "לֵיהּ", "וְלָא", "עֲבַד", "כְּלוּם.", "חָזַר", "לְגַבֵּיהּ", "אֲמַר", "לֵיהּ.", "אֲנָא", "יְדַע", "אִילּוּ", "הֲוָה", "דָמִיךְ", "לָא", "הֲוָה", "מִיתְעַר", "עַל", "יָדָךְ."]

abbrev succeeds (keptSilence believesResurrection : Bool) := keptSilence && believesResurrection

def inPassage (p : Person) : Bool :=
  if p = «elisha» then decide ((words.drop 8).take 2 = ["שֶׁבָּא", "אֱלִישָׁע"]) else
  if p = «gechazi» then decide ((words.drop 43).take 2 = ["וּלְאַיִין", "גֵּיחֲזִי."]) else
  if p = «shunamites» then decide ((words.drop 13).take 1 = ["שֶׁלַּשׁוּנָמִית"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «elisha» = true ∧
     inPassage «gechazi» = true ∧
     inPassage «shunamites» = true ∧
     (words.drop 55).take 7 = ["לֵית", "דִּמְחַיֶּה", "מֵתִים", "אֶלָּא", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא."]) ∧
    (succeeds k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (b : Bool) :
    (inPassage «elisha» = true ∧
     inPassage «gechazi» = true ∧
     inPassage «shunamites» = true ∧
     (words.drop 79).take 10 = ["אֲנָא", "יְדַע", "אִילּוּ", "הֲוָה", "דָמִיךְ", "לָא", "הֲוָה", "מִיתְעַר", "עַל", "יָדָךְ."]) ∧
    (succeeds false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GehaziDeniedTheResurrection
