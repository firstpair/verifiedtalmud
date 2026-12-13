import VerifiedTalmud.Catalog
/-! 2:1:7. The story following Rabbi Yose son of Rabbi Bon’s account describes two hired witnesses. Removing even one from the intended pair leaves too few to supply two supporting accounts. With one disclosure, at least three original reports would be required to leave two. This is a count alone and does not validate any false testimony. -/
namespace Talmud.TheTwoWitnessesAndTheGift
open Catalog

def words : List String := ["וּמַה", "קִיְלְקוּל", "הֲוָה", "תַמָּן.", "שֶׁהָיוּ", "אוֹמְרִים.", "עֲצֶרֶת", "לְאַחַר", "הַשַּׁבָּת.", "וְהָיוּ", "יוֹצְאִין", "עָלָיו", "מִבָּעֶרֶב", "בְּחֶזְקַת", "שֶׁנִּתְקַדֵּשׁ.", "מֵעַתָּה", "עַל", "נִיסָן", "לָא", "יְקַבְּלִינוּן.", "עַל", "שְׁאַר", "יַרְחַיָא", "יְקַבְּלִינוּן.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "עִיקַּר", "קִלְקַלתְּהוֹן", "מִן", "אָדָר", "הֲוָות.", "מֵעַתָּה", "כַּד", "הִיא", "דִכְוַותְהוֹן", "יְקַבְּלִינוּן.", "אִין", "לֵית", "הִוּא", "דִכְוַותְהוֹן", "לָא", "יְקַבְּלִינוּן.", "זוֹ", "מִפְּנֵי", "זוֹ.", "מַעֲשֶׂה", "שֶׁשָּׂ‍כְרוּ", "בַיְיתוּסִין", "שְׁנֵי", "עֵידֵי", "שֶׁקֶר", "לְהָעִיד", "עַל", "הַחוֹדֶשׁ", "שֶׁנִּתְקַדֵּשׁ.", "וּבָא", "אֶחָד", "וְהֵעִיד", "עֵדוּתוֹ", "וְהָלַךְ", "לוֹ.", "וּבָא", "אַחֵר", "וְאָמַר.", "עוֹלֶה", "הָיִיתִי", "בְּמַעֲלֶה", "אֲדוּמִים", "וּרְאִיתִיו", "רָבוּץ", "בֵּין", "שְׁנֵי", "סְלָעִים", "רֹאשׁוֹ", "דוֹמֶה", "לָעֶגֶל", "אָזְנָיו", "דּוֹמוֹת", "לַגְּדִי.", "וּרְאִיתִיו", "וְנִבְהַלְתִּי", "וְנִרְתַּעְתִּי", "לַאֲחוֹרַיי.", "וַהֲרֵי", "מָאתַיִם", "זוּז", "קְשׁוּרִים", "בַּאֲפוּנְדָּתִי.", "אָ‍מְרוּ", "לוֹ.", "הֲרֵי", "מָאתַיִם", "זוּז", "נְתוּנִין", "לָךְ", "בְמַתָּנָה.", "וּשְׁלוֹחֶיךָ", "יָבֹאוּ", "וְיִלְקוּ.", "אַתָּה", "לָמָּה", "הִכְנַסְתָּה", "עַצְמָךְ", "לְמִסְפֵּק.", "אָמַר", "לָהֶן.", "רָאִיתִי", "אוֹתָם", "מְבַקְּשִׁין", "לְהַטְעוֹת", "אֶת", "חֲכָמִים.", "אָמַרְתִּי.", "מוֹטָּב", "שֶׁאֵלֵךְ", "אֲנִי", "וְנוֹדִיעַ", "לַחֲכָמִים."]

def corroborate (reports disclosures : Nat) := 2 ≤ reports - disclosures

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 25).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 51).take 3 = ["שְׁנֵי", "עֵידֵי", "שֶׁקֶר"] ∧
     (words.drop 58).take 6 = ["וּבָא", "אֶחָד", "וְהֵעִיד", "עֵדוּתוֹ", "וְהָלַךְ", "לוֹ."] ∧
     (words.drop 64).take 3 = ["וּבָא", "אַחֵר", "וְאָמַר."]) ∧
    (¬ corroborate 2 d ↔ 0 < d) := by
  refine ⟨by decide, ?_⟩
  unfold corroborate
  omega

theorem consequence (n : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 116).take 5 = ["מוֹטָּב", "שֶׁאֵלֵךְ", "אֲנִי", "וְנוֹדִיעַ", "לַחֲכָמִים."]) ∧
    (corroborate n 1 ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold corroborate
  omega

end Talmud.TheTwoWitnessesAndTheGift
