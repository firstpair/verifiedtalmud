import VerifiedTalmud.Catalog
/-! 7:1:1–3. The flags record a valid marriage and slaves held as iron sheep, for whose loss the husband answers. Her own slaves of usufruct do not eat. The first flag selects Rabbi Lazar’s reason, reported by Rabbi Hila, that only one fit to eat enables others; false selects Rabbi Yoḥanan’s reason of a penalty, which is absent in this case. Rabbi Lazar is taken as ben Pedat. -/
namespace Talmud.SlavesOfIronSheep
open Catalog

def paragraph1 : List String := ["משנה:", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "גְּרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֵן", "הֶדְיוֹט", "הִכְנִיסָה", "לוֹ", "עַבְדֵי", "מְלוֹג", "וְעַבְדֵי", "צֹאן", "בַּרְזֶל.", "עַבְדֵי", "מְלוֹג", "לא", "יֹאכְלוּ", "בַתְּרוּמָה", "עַבְדֵי", "צֹאן", "בַּרְזֶל", "יֹאכְלוּ", "בַתְּרוּמָה.", "וְאֵילּוּ", "הֵן", "עַבְדֵי", "מְלוֹג", "אִם", "מֵתוּ", "מֵתוּ", "לָהּ", "וְאִם", "הוֹתִירוּ", "הוֹתִירוּ", "לָהּ.", "אַף", "עַל", "פִּי", "שֶׁהוּא", "חַיָיב", "בִּמְזוֹנוֹתָן", "הֲרֵי", "אֵילּוּ", "לא", "יֹאכְלוּ", "בַתְּרוּמָה.", "וְאֵילּוּ", "הֵן", "עַבְדֵי", "צֹאן", "בַּרְזֶל", "אִם", "מֵתוּ", "מֵתוּ", "לוֹ", "וְאִם", "הוֹתִירוּ", "הוֹתִירוּ", "לוֹ.", "הוֹאִיל", "וְהוּא", "חַיָיב", "בָּאַחֵרָיוֹתָן", "אֵילּוּ", "יֹאכְלוּ", "בַתְּרוּמָה."]
def paragraph2 : List String := ["הלכה:", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "כול׳.", "מְנַיִין", "לְכֹהֵן", "שֶׁנָּשָׂא", "אִשָּׁה", "וְקָנָה", "לוֹ", "עֲבָדִים", "שֶׁיֹּאכְלוּ", "בַתְּרוּמָה.", "תַּלְמוּד", "לוֹמַר", "וְכֹהֵן", "כִּי", "יִקְנֶה", "נֶפֶשׁ", "קִנְיַין", "כַּסְפּוֹ", "וגו׳.", "מְנַיִין", "לְאִשְׁתּוֹ", "שֶׁקָּנְתָה", "עֲבָדִים", "וַעֲבָדֶיהָ", "עֲבָדִים", "שֶׁיֹּאכְלוּ", "בַתְּרוּמָה.", "תַּלְמוּד", "לוֹמַר", "וְכֹהֵן", "כִּי", "יִקְנֶה", "נֶפֶשׁ", "קִנְיַין", "כַּסְפּוֹ.", "אַף", "קִנְיָינוֹ", "שֶׁקָּנָה", "קִנְיָין", "אוֹכֵל.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "הֵם", "יֹאכְלוּ", "וְהֵם", "יַאֲכִילוּ.", "בְּעֶבֶד", "שֶׁקָּנָה", "עֲבָדִים", "עַל", "מְנָת", "שֶׁיִּהְיֶה", "לְרַבּוֹ", "רְשׁוּת", "בָּהֶן", "הִיא", "מַתְנִיתָא.", "אֲבָל", "בְּעֶבֶד", "שֶׁקָּנָה", "עֲבָדִים", "עַל", "מְנָת", "[שֶׁלֹּא", "יְהֵא]", "לְרַבּוֹ", "רְשׁוּת", "בָּהֶן", "קִנְיָינוֹ", "הוּא.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "עֶבֶד", "שֶׁקָּנָה", "עֲבָדִים", "עַל", "מְנָת", "שֶׁלֹּא", "יְהֵא", "רְשׁוּת", "לְרַבּוֹ", "בָּהֶן", "וּמֵת.", "כָּל", "הַקּוֹדֵם", "בָּהֶן", "זָכָה.", "וְהָכָא", "לֹא", "קִנְיָין", "קִנְיָינוֹ", "הוּא."]
def paragraph3 : List String := ["רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "הֵם", "יֹאכְלוּ", "וְהֵם", "יַאֲכִילוּ.", "הָרָאוּי", "לוֹכַל", "מַאֲכִיל", "וְשֶׁאֵינוֹ", "רָאוּי", "לוֹכַל", "אֵינוֹ", "מַאֲכִיל.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "מִשּׁוּם", "קְנָס.", "מַה", "נְפַק", "מִן", "בֵּינֵיהוֹן.", "עֶבֶד", "עָרֵל", "שֶׁקָּנָה", "לוֹ", "עֲבָדִים.", "אִין", "תֵּימַר", "קְנָס.", "אֵין", "כָּאן", "קְנָס.", "וְאִין", "תֵּימַר", "הָרָאוּי", "לֶאֱכוֹל", "מַאֲכִיל.", "וְזֶה", "הוֹאִיל", "וְאֵינוֹ", "רָאוּי", "לֶאֱכוֹל", "אֵינוֹ", "מַאֲכִיל."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev slavesEat (validMarriage ironSheep : Bool) := validMarriage || ironSheep
abbrev slaveFeedsSlaves (reasonIsFitness ownerFitToEat : Bool) := !reasonIsFitness || ownerFitToEat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 112).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 116).take 3 = ["רִבִּי", "הִילָא", "בְשֵׁם"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 118).take 3 = ["בְשֵׁם", "רִבִּי", "לָעְזָר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 195).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 61).take 7 = ["הוֹאִיל", "וְהוּא", "חַיָיב", "בָּאַחֵרָיוֹתָן", "אֵילּוּ", "יֹאכְלוּ", "בַתְּרוּמָה."]) ∧
    (slavesEat false i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 187).take 8 = ["הָרָאוּי", "לוֹכַל", "מַאֲכִיל", "וְשֶׁאֵינוֹ", "רָאוּי", "לוֹכַל", "אֵינוֹ", "מַאֲכִיל."]) ∧
    (slaveFeedsSlaves false o = true ∧ (slaveFeedsSlaves true o = true ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SlavesOfIronSheep
